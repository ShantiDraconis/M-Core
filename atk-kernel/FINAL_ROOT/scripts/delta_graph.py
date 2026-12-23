from graphlib import TopologicalSorter, CycleError

def order(tasks, completed=()):
    completed=set(completed)
    ids=[t['id'] for t in tasks]
    if len(ids)!=len(set(ids)): raise ValueError('duplicate id')
    graph={t['id']:set(t.get('depends_on',[]))-completed for t in tasks if t['id'] not in completed}
    if any(d not in graph for deps in graph.values() for d in deps): raise ValueError('unknown dependency')
    return list(TopologicalSorter(graph).static_order())

if __name__=='__main__':
    assert order([{'id':'b','depends_on':['a']},{'id':'a'}])==['a','b']
    assert order([{'id':'b','depends_on':['a']}],['a'])==['b']
    for tasks, error in [([{'id':'a','depends_on':['a']}],CycleError),([{'id':'a','depends_on':['b']},{'id':'b','depends_on':['a']}],CycleError),([{'id':'a','depends_on':['x']}],ValueError),([{'id':'a'},{'id':'a'}],ValueError)]:
        try: order(tasks)
        except error: pass
        else: raise AssertionError(tasks)
    print('6/6 PASS')
