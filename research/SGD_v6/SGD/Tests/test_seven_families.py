import unittest
from run_family import run,typed_json
class AllFamilies(unittest.TestCase):
 def test_seven_executable_specialists(self):
  rs=[
  {"family":"hodge","input":{"cycles":[[1,0]],"target":[1,0]}},
  {"family":"bsd","input":{"p":2,"normalized_cardinalities":[1,4,8,8]}},
  {"family":"pnp","input":{"n_variables":1,"circuit":{"op":"input","index":0}}},
  {"family":"riemann","operation":"rh-gram","input":{"gram":[[2,1],[1,2]],"target_inner_products":[1,1]}},
  {"family":"yangmills","operation":"ym-gap","input":{"atoms":[[1,1],[2,3]],"m":2}},
  {"family":"navierstokes","operation":"ns-hf","input":{"N":1000}},
  {"family":"beal","input":{"tuple":[2,7,57,3,5,7]}}]
  for r in rs:
   with self.subTest(family=r["family"]):
    self.assertFalse(run(r)["terminal_discharge"])
 def test_null_is_not_numeric_zero(self):
  x=typed_json({"witness":None,"support_inf":None})
  self.assertNotEqual(x["witness"],0)
  self.assertEqual(x["support_inf"]["state"],"EMPTY_SUPPORT_NO_FINITE_INFIMUM_ASSIGNED")
