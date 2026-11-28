"""Column transfer for axis-parallel grid tilings by rotatable 2-by-3 tiles."""
from collections import Counter, deque
from functools import cache


@cache
def compositions(height):
    """Bottom-to-top lists of tile heights spanning a vacant interval."""
    if height == 0:
        return ((),)
    return tuple((h,) + rest for h in (2, 3) if h <= height
                 for rest in compositions(height - h))


def new_bands(heights):
    return tuple((h, 5 - h) for h in heights)


def initial_states(height):
    return tuple(new_bands(parts) for parts in compositions(height))


@cache
def transitions(profile):
    """All successor profiles, paired with the newly formed fourfold count.

    A band's second coordinate includes the current column. Only a run made
    entirely of expiring bands can contain the four corners of a new meeting.
    """
    if not profile:
        return (((), 0),)
    h, r = profile[0]
    if r > 1:
        return tuple((((h, r - 1),) + tail, cost)
                     for tail, cost in transitions(profile[1:]))
    length = 0
    old_ends = set()
    i = 0
    while i < len(profile) and profile[i][1] == 1:
        length += profile[i][0]
        old_ends.add(length)
        i += 1
    old_ends.remove(length)
    result = []
    for parts in compositions(length):
        position = 0
        added = 0
        for band in parts[:-1]:
            position += band
            added += position in old_ends
        for tail, cost in transitions(profile[i:]):
            result.append((new_bands(parts) + tail, added + cost))
    return tuple(result)


def terminal(profile):
    return all(r == 1 for _, r in profile)


def graph(height, max_cost=0):
    starts = initial_states(height)
    todo = deque(starts)
    edges = {}
    while todo:
        state = todo.popleft()
        if state in edges:
            continue
        edges[state] = [(new, cost) for new, cost in transitions(state)
                        if max_cost is None or cost <= max_cost]
        todo.extend(new for new, _ in edges[state] if new not in edges)
    return starts, edges


def counts(height, last, max_cost):
    """Row n gives counts for each exact defect from 0 to max_cost."""
    if last < 0 or max_cost < 0:
        raise ValueError('last and max_cost must be nonnegative')
    rows = [[1] + [0] * max_cost]
    layer = Counter((p, 0) for p in initial_states(height))
    for n in range(1, last + 1):
        row = [0] * (max_cost + 1)
        for (p, total), ways in layer.items():
            if terminal(p):
                row[total] += ways
        rows.append(row)
        if n == last:
            break
        following = Counter()
        for (p, total), ways in layer.items():
            for new, cost in transitions(p):
                if cost + total <= max_cost:
                    following[new, cost + total] += ways
        layer = following
    return rows
