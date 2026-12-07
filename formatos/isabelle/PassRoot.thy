theory PassRoot
  imports Main
begin
datatype problem = RH | NS | PNP | Hodge | BSD | YM | Poincare | Beal
definition pass_closed :: "bool => bool => bool => bool => bool" where
  "pass_closed l c a r = (l & c & a & r)"
definition pass_open :: "bool => bool => bool => bool => bool" where
  "pass_open l c a r = (l & (~ pass_closed l c a r))"
definition final_root :: "(problem => bool) => (problem => bool) => (problem => bool) => (problem => bool) => bool" where
  "final_root L C A R = (ALL p. pass_closed (L p) (C p) (A p) (R p))"
lemma root_sound: "final_root L C A R ==> C p"
  unfolding final_root_def pass_closed_def by blast
lemma open_blocks_root: "pass_open (L p) (C p) (A p) (R p) ==> ~ final_root L C A R"
  unfolding pass_open_def final_root_def by blast
lemma root_of_evidence:
  "(ALL p. L p) ==> (ALL p. C p) ==> (ALL p. A p) ==> (ALL p. R p) ==> final_root L C A R"
  unfolding final_root_def pass_closed_def by blast
end
