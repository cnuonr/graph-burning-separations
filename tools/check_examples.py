"""Independent finite checks of the first counterexample in each family."""
from collections import deque
from itertools import combinations


def adjacency(order, edges):
    graph = [set() for _ in range(order)]
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)
    return graph


def layered_path(levels):
    heights = list(range(levels)) + [1] * levels
    return adjacency(
        len(heights),
        ((u, v) for u, v in combinations(range(len(heights)), 2)
         if abs(heights[u] - heights[v]) == 1),
    )


def cherry_tree(branches):
    edges = []
    for i in range(branches):
        stem = 1 + 3 * i
        edges.extend([(0, stem), (stem, stem + 1), (stem, stem + 2)])
    return adjacency(1 + 3 * branches, edges)


def distances(graph, start):
    result = [-1] * len(graph)
    result[start] = 0
    queue = deque([start])
    while queue:
        current = queue.popleft()
        for neighbour in graph[current]:
            if result[neighbour] == -1:
                result[neighbour] = result[current] + 1
                queue.append(neighbour)
    if -1 in result:
        raise ValueError("Expected a connected graph")
    return result


def burning_number(graph):
    distance = [distances(graph, v) for v in range(len(graph))]
    full = (1 << len(graph)) - 1
    balls = []
    for rounds in range(1, len(graph) + 1):
        radius = rounds - 1
        balls.append([sum(1 << v for v, d in enumerate(row) if d <= radius)
                      for row in distance])

        def can_finish(covered, sources):
            time = len(sources)
            if time == rounds:
                return covered == full
            for source in range(len(graph)):
                if all(distance[earlier][source] >= time - j
                       for j, earlier in enumerate(sources)):
                    after = covered | balls[rounds - time - 1][source]
                    if can_finish(after, sources + (source,)):
                        return True
            return False

        if can_finish(0, ()):
            return rounds
    raise ArithmeticError("No burning sequence")


def slater_number(graph):
    total = 0
    for k, degree in enumerate(sorted(map(len, graph), reverse=True), 1):
        total += degree
        if k + total >= len(graph):
            return k
    raise ArithmeticError("No Slater witness")


def power_domination_number(graph):
    neighbours = [sum(1 << v for v in hood) for hood in graph]
    full = (1 << len(graph)) - 1
    for k in range(len(graph) + 1):
        for seeds in combinations(range(len(graph)), k):
            observed = 0
            for v in seeds:
                observed |= (1 << v) | neighbours[v]
            while True:
                if observed == full:
                    return k
                updated = observed
                for v, hood in enumerate(neighbours):
                    if observed & (1 << v):
                        unseen = hood & ~observed
                        if unseen.bit_count() == 1:
                            updated |= unseen
                if updated == observed:
                    break
                observed = updated
    raise ArithmeticError("No power dominating set")


def main():
    path = layered_path(16)
    first = (len(path), slater_number(path), burning_number(path))
    if first != (32, 2, 4):
        raise ValueError(f"Unexpected row 16 witness: {first}")
    print("Row 16: 32 vertices, Slater number 2, burning number 4")

    tree = cherry_tree(5)
    second = (len(tree), burning_number(tree), power_domination_number(tree))
    if second != (16, 3, 5):
        raise ValueError(f"Unexpected row 54 witness: {second}")
    print("Row 54: 16 vertices, burning number 3, power domination number 5")


if __name__ == "__main__":
    main()
