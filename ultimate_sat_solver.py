import itertools, random, time
import matplotlib.pyplot as plt
import networkx as nx

class SolverNode:
    def __init__(self, assignment=None, parent=None, level=0, branch_var=None, reason=None, conflict=False):
        self.assignment = dict(assignment) if assignment else {}
        self.parent = parent
        self.level = level
        self.branch_var = branch_var
        self.reason = reason
        self.children = []
        self.conflict = conflict
        self.id = str(id(self))
    def add_child(self, node):
        self.children.append(node)

def DPLL(clauses, assignment, depth=0, trail=None, G=None, parent=None, allnodes=None, proof=None):
    if G is None:
        G = nx.DiGraph()
    if allnodes is None:
        allnodes = []
    if proof is None:
        proof = []
    def unit_propagate():
        changed = True
        while changed:
            changed = False
            for c in clauses:
                unassigned = [l for l in c if abs(l) not in assignment]
                if len(unassigned) == 1:
                    l = unassigned[0]
                    val = l > 0
                    assignment[abs(l)] = val
                    proof.append(('unit', abs(l), val, [tuple(c)]))
                    changed = True
    unit_propagate()
    satisfied = all(any(assignment.get(abs(lit), lit>0) == (lit>0) for lit in clause) for clause in clauses)
    if satisfied:
        node = SolverNode(assignment, parent, depth, None, 'SAT')
        allnodes.append(node)
        if parent: parent.add_child(node)
        if G and parent: G.add_edge(parent.id, node.id, label=f"SAT✓")
        return True, assignment, node, proof
    for clause in clauses:
        if all((abs(l) in assignment and assignment[abs(l)] != (l>0)) for l in clause):
            node = SolverNode(assignment, parent, depth, None, 'UNSAT', conflict=True)
            allnodes.append(node)
            if parent: parent.add_child(node)
            if G and parent: G.add_edge(parent.id, node.id, label=f"✗Conflict {clause}")
            proof.append(('conflict', clause))
            return False, assignment, node, proof
    vars = set(abs(l) for clause in clauses for l in clause)
    free = [v for v in vars if v not in assignment]
    if not free:
        node = SolverNode(assignment, parent, depth, None, 'NoVars', conflict=True)
        allnodes.append(node)
        if parent: parent.add_child(node)
        return False, assignment, node, proof
    var = random.choice(free)
    for val in [True, False]:
        assignment_cp = dict(assignment)
        assignment_cp[var] = val
        trail_cp = trail[:] if trail is not None else []
        trail_cp.append((var, val))
        node = SolverNode(assignment_cp, parent, depth, var, f"try {var}={'T' if val else 'F'}")
        allnodes.append(node)
        if parent: parent.add_child(node)
        if G: G.add_edge(parent.id if parent else "root", node.id, label=f"{var}={'T' if val else 'F'}")
        sat, model, ret_child, prf = DPLL(clauses, assignment_cp, depth+1, trail_cp, G, node, allnodes, proof)
        if sat:
            return True, model, ret_child, proof
    node = SolverNode(assignment, parent, depth, var, f"Backtrack", conflict=True)
    allnodes.append(node)
    if parent: parent.add_child(node)
    return False, assignment, node, proof

def summarize_proof(proof):
    explanation = []
    for step in proof:
        if step[0] == "unit":
            _, var, val, _ = step
            explanation.append(f"By unit propagation: {var} is set to {'True' if val else 'False'}.")
        if step[0] == "conflict":
            _, clause = step
            explanation.append(f"Conflict found with clause: {clause}. Backtracking.")
    return "\n".join(explanation)

def draw_search_tree(nodes):
    import networkx as nx
    import matplotlib.pyplot as plt

    G = nx.DiGraph()
    node_type = {}
    labels = {}
    node_depth = {}
    for node in nodes:
        G.add_node(node.id)
        if node.conflict:
            node_type[node.id] = 'conflict'
        elif node.reason == 'SAT':
            node_type[node.id] = 'sat'
        elif "unit" in (node.reason or "").lower():
            node_type[node.id] = 'unit'
        else:
            node_type[node.id] = 'branch'
        assignment = {k: v for k, v in node.assignment.items() if k and abs(k) < 1000}
        lbl = ""
        if node.branch_var:
            val = node.assignment.get(node.branch_var, None)
            lbl = f"x{node.branch_var}={'T' if val else 'F'}"
        elif node_type[node.id] == 'sat':
            lbl = "SAT"
        elif node_type[node.id] == 'conflict':
            lbl = "❌ Conflict"
        elif node_type[node.id] == 'unit':
            lbl = "Unit"
        else:
            lbl = "Branch"
        if assignment:
            lbl += "\n[" + ",".join(f"{k}={'T' if v else 'F'}" for k, v in assignment.items() if v) + "]"
        labels[node.id] = lbl
        node_depth[node.id] = node.level
        for child in node.children:
            G.add_edge(node.id, child.id)

    depths = [d for d in node_depth.values()]
    maxwidth = max([len([1 for d in node_depth.values() if d == depth]) for depth in set(depths)]) if depths else 1
    spacing = 1.5
    node_pos = {}
    by_level = {}
    for n in G.nodes():
        lvl = node_depth.get(n, 0)
        by_level.setdefault(lvl, []).append(n)
    for lvl, ns in by_level.items():
        for i, n in enumerate(ns):
            node_pos[n] = [i*spacing - (len(ns)-1)*spacing/2, -lvl*spacing]

    kind_to_color = {'sat': 'limegreen', 'conflict': 'firebrick', 'unit': 'gold', 'branch': 'royalblue'}
    node_color = [kind_to_color[node_type[n]] for n in G.nodes()]
    kind_to_disp = {'sat': 'SAT', 'conflict': 'Conflict', 'unit': 'Unit Prop', 'branch': 'Branch'}

    plt.figure(figsize=(max(12, maxwidth*2), max(6, max(node_depth.values(),default=1)*1.15)))
    nx.draw(G, node_pos, labels=labels, node_size=2600, font_size=11,
            node_color=node_color, font_weight='bold',
            edge_color='gray', width=2, arrows=True, arrowstyle='-|>')
    nx.draw_networkx_edges(G, node_pos, width=2, alpha=0.7, connectionstyle='arc3,rad=0.02', arrows=True)
    handles = [plt.Line2D([0], [0], marker='o', color='w', label=disp,
                markerfacecolor=color, markersize=15) for kind, color in kind_to_color.items() for disp in [kind_to_disp[kind]]]
    plt.legend(handles=handles, loc='upper center', ncol=4, bbox_to_anchor=(0.5, 1.12))
    plt.title("SAT Solver Enhanced Backtrack/Search Tree\n(Green=SAT, Red=Conflict, Yellow=Unit, Blue=Branch)")
    plt.axis('off')
    plt.tight_layout()
    plt.savefig("sat_search_tree.png", dpi=200)  # Save PNG output
    print("Saved tree visualization as sat_search_tree.png")
    plt.show()

def run_demo():
    print("Ultimate Impossible SAT/Constraint Solver\n")
    print("Custom 3-variable SAT example for visual effect:\n")
    cnf = [
        [1, 2],      # x1 or x2
        [-1, 3],     # not x1 or x3
        [-2, -3],    # not x2 or not x3
        [1, -3],     # x1 or not x3
        [-1, -2, -3] # not x1 or not x2 or not x3
    ]
    print("CNF clauses:")
    for clause in cnf:
        print(clause)

    print("\nSolving... (instant for small SATs)")
    t0 = time.time()
    allnodes = []
    sat, model, root, proof = DPLL(cnf, {}, trail=[], G=None, parent=None, allnodes=allnodes, proof=[])
    tdt = time.time() - t0
    if sat:
        print("[SAT] Satisfiable! Time: %.2fs" % tdt)
        print("Assignment (True vars):", [k for k, v in model.items() if v])
    else:
        print("[UNSAT] Unsolvable.")
    print("\nProof/explanation:")
    print(summarize_proof(proof))
    print("\nVisualizing search tree...")
    draw_search_tree(allnodes)
    print("\nTotal nodes explored:", len(allnodes))

if __name__ == "__main__":
    run_demo()
