import IU822RealizeBase
import IU822Probability
import IU822Games

namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open DiagProb

theorem dcantorSubset (A : α) :
    Expressible (M := M) (fun valuation => cantorSubset (valuation A)) :=
  dall (dimp (dmem (.inr ()) (.inl A)) (dbinary (.inr ())))

theorem dagrees (r x n : α) :
    Expressible (M := M) (fun valuation => agrees (valuation r) (valuation x) (valuation n)) :=
  dall (dimp (dmem (.inr ()) (.inl n)) (dall (diff (dapp (.inl (.inl r)) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl x)) (.inl (.inr ())) (.inr ())))))

theorem dcylinder (A r n : α) :
    Expressible (M := M) (fun valuation => cylinder (valuation A) (valuation r) (valuation n)) :=
  dall (diff (dmem (.inr ()) (.inl A)) (dand (dbinary (.inr ())) (dagrees (.inr ()) (.inl r) (.inl n))))

theorem dsequenceIn (F D : α) :
    Expressible (M := M) (fun valuation => sequenceIn (valuation F) (valuation D)) :=
  dex (dand (domega (.inr ())) (dgraph (.inl F) (.inr ()) (.inl D)))

theorem dinUnion (F r : α) :
    Expressible (M := M) (fun valuation => inUnion (valuation F) (valuation r)) :=
  dex (dex (dand (dnat (.inl (.inr ()))) (dand (dapp (.inl (.inl F)) (.inl (.inr ())) (.inr ())) (dmem (.inl (.inl r)) (.inr ())))))

theorem dunionOf (F A : α) :
    Expressible (M := M) (fun valuation => unionOf (valuation F) (valuation A)) :=
  dall (diff (dmem (.inr ()) (.inl A)) (dinUnion (.inl F) (.inr ())))

theorem dcylinderSigma (D : α) :
    Expressible (M := M) (fun valuation => cylinderSigma (valuation D)) :=
  dand (dall (dimp (dmem (.inr ()) (.inl D)) (dcantorSubset (.inr ())))) (dand (dall (dall (dimp (dbinary (.inl (.inr ()))) (dimp (dnat (.inr ())) (dex (dand (dmem (.inr ()) (.inl (.inl (.inl D)))) (dcylinder (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inr ()))))))))) (dand (dall (dimp (dmem (.inr ()) (.inl D)) (dex (dand (dmem (.inr ()) (.inl (.inl D))) (dall (diff (dmem (.inr ()) (.inl (.inr ()))) (dand (dbinary (.inr ())) (dnot (dmem (.inr ()) (.inl (.inl (.inr ())))))))))))) (dall (dimp (dsequenceIn (.inr ()) (.inl D)) (dex (dand (dmem (.inr ()) (.inl (.inl D))) (dunionOf (.inl (.inr ())) (.inr ()))))))))

theorem dborel (A : α) :
    Expressible (M := M) (fun valuation => borel (valuation A)) :=
  dand (dcantorSubset A) (dall (dimp (dcylinderSigma (.inr ())) (dmem (.inl A) (.inr ()))))

theorem dborelFamily (D : α) :
    Expressible (M := M) (fun valuation => borelFamily (valuation D)) :=
  dand (dcylinderSigma D) (dall (diff (dmem (.inr ()) (.inl D)) (dborel (.inr ()))))

theorem ddisjointSequence (F : α) :
    Expressible (M := M) (fun valuation => disjointSequence (valuation F)) :=
  dall (dall (dimp (dnat (.inl (.inr ()))) (dimp (dnat (.inr ())) (dimp (dnot (deq (.inl (.inr ())) (.inr ()))) (dall (dall (dimp (dapp (.inl (.inl (.inl (.inl F)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (dimp (dapp (.inl (.inl (.inl (.inl F)))) (.inl (.inl (.inr ()))) (.inr ())) (dall (dimp (dmem (.inr ()) (.inl (.inl (.inr ())))) (dnot (dmem (.inr ()) (.inl (.inr ()))))))))))))))

theorem dnowhereDense (A : α) :
    Expressible (M := M) (fun valuation => nowhereDense (valuation A)) :=
  dand (dcantorSubset A) (dall (dall (dimp (dbinary (.inl (.inr ()))) (dimp (dnat (.inr ())) (dex (dex (dand (dbinary (.inl (.inr ()))) (dand (dnat (.inr ())) (dand (dor (deq (.inr ()) (.inl (.inl (.inr ())))) (dmem (.inl (.inl (.inr ()))) (.inr ()))) (dand (dagrees (.inl (.inr ())) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dall (dimp (dmem (.inr ()) (.inl (.inl (.inl (.inl (.inl A)))))) (dnot (dagrees (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inr ()))))))))))))))))

theorem dfraction (a b : α) :
    Expressible (M := M) (fun valuation => fraction (valuation a) (valuation b)) :=
  dand (dnat a) (dand (dnat b) (dnot (dzero b)))

theorem dratioLT (a b c d : α) :
    Expressible (M := M) (fun valuation => ratioLT (valuation a) (valuation b) (valuation c) (valuation d)) :=
  dex (dex (dand (dmul (.inl (.inl a)) (.inl (.inl d)) (.inl (.inr ()))) (dand (dmul (.inl (.inl c)) (.inl (.inl b)) (.inr ())) (dmem (.inl (.inr ())) (.inr ())))))

theorem dunitCut (v : α) :
    Expressible (M := M) (fun valuation => unitCut (valuation v)) :=
  dand (dall (dimp (dmem (.inr ()) (.inl v)) (dex (dex (dand (dorderedPair (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dand (dfraction (.inl (.inr ())) (.inr ())) (dmem (.inl (.inr ())) (.inr ())))))))) (dall (dall (dimp (dfraction (.inl (.inr ())) (.inr ())) (diff (dapp (.inl (.inl v)) (.inl (.inr ())) (.inr ())) (dex (dex (dand (dfraction (.inl (.inr ())) (.inr ())) (dand (dapp (.inl (.inl (.inl (.inl v)))) (.inl (.inr ())) (.inr ())) (dratioLT (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ()))))))))))

theorem drationalValue (v a b : α) :
    Expressible (M := M) (fun valuation => rationalValue (valuation v) (valuation a) (valuation b)) :=
  dand (dunitCut v) (dand (dfraction a b) (dall (dall (dimp (dfraction (.inl (.inr ())) (.inr ())) (diff (dapp (.inl (.inl v)) (.inl (.inr ())) (.inr ())) (dratioLT (.inl (.inr ())) (.inr ()) (.inl (.inl a)) (.inl (.inl b))))))))

theorem dsumCut (v w z : α) :
    Expressible (M := M) (fun valuation => sumCut (valuation v) (valuation w) (valuation z)) :=
  dall (dall (dimp (dfraction (.inl (.inr ())) (.inr ())) (diff (dapp (.inl (.inl z)) (.inl (.inr ())) (.inr ())) (dex (dex (dex (dex (dand (dfraction (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (dand (dfraction (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dor (dzero (.inl (.inl (.inl (.inr ()))))) (dapp (.inl (.inl (.inl (.inl (.inl (.inl v)))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ())))) (dand (dor (dzero (.inl (.inl (.inr ())))) (dapp (.inl (.inl (.inl (.inl (.inl (.inl w)))))) (.inl (.inl (.inr ()))) (.inl (.inr ())))) (dand (dadd (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inr ())) (dratioLT (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inr ()) (.inl (.inr ())))))))))))))))

theorem dpartialSums (μ F S : α) :
    Expressible (M := M) (fun valuation => partialSums (valuation μ) (valuation F) (valuation S)) :=
  dand (dex (dsequenceIn (.inl S) (.inr ()))) (dand (dall (dall (dimp (dnat (.inl (.inr ()))) (dimp (dapp (.inl (.inl S)) (.inl (.inr ())) (.inr ())) (dunitCut (.inr ())))))) (dand (dex (dand (dzero (.inr ())) (dapp (.inl S) (.inr ()) (.inr ())))) (dall (dall (dimp (dnat (.inl (.inr ()))) (dimp (dsucc (.inl (.inr ())) (.inr ())) (dex (dex (dex (dex (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl F)))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inr ()))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl μ)))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl S)))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inr ()))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl S)))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inr ())) (dsumCut (.inl (.inr ())) (.inl (.inl (.inr ()))) (.inr ()))))))))))))))))

theorem dcountablyAdditive (μ D : α) :
    Expressible (M := M) (fun valuation => countablyAdditive (valuation μ) (valuation D)) :=
  dall (dimp (dsequenceIn (.inr ()) (.inl D)) (dimp (ddisjointSequence (.inr ())) (dex (dex (dex (dand (dunionOf (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl μ)))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dpartialSums (.inl (.inl (.inl (.inl μ)))) (.inl (.inl (.inl (.inr ())))) (.inr ())) (dall (dall (dimp (dfraction (.inl (.inr ())) (.inr ())) (diff (dapp (.inl (.inl (.inl (.inr ())))) (.inl (.inr ())) (.inr ())) (dex (dex (dand (dnat (.inl (.inr ()))) (dand (dapp (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inr ())) (.inr ())) (dapp (.inr ()) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))))))))))))))))))))

theorem dnormalized (μ : α) :
    Expressible (M := M) (fun valuation => normalized (valuation μ)) :=
  dex (dex (dex (dex (dand (dall (diff (dmem (.inr ()) (.inl (.inl (.inl (.inl (.inr ())))))) (dbinary (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl μ)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dzero (.inl (.inr ()))) (dand (dsucc (.inl (.inr ())) (.inr ())) (dand (drationalValue (.inl (.inl (.inr ()))) (.inr ()) (.inr ())) (dapp (.inl (.inl (.inl (.inl μ)))) (.inl (.inr ())) (.inl (.inr ())))))))))))

theorem dtwoPower (n k : α) :
    Expressible (M := M) (fun valuation => twoPower (valuation n) (valuation k)) :=
  dand (dnat n) (dand (dnat k) (dex (dex (dex (dex (dex (dand (dsucc (.inl (.inl (.inl (.inl (.inl n))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dgraph (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ())))) (dand (dzero (.inl (.inr ()))) (dand (dsucc (.inl (.inr ())) (.inr ())) (dand (dapp (.inl (.inl (.inl (.inr ())))) (.inl (.inr ())) (.inr ())) (dand (dapp (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inl (.inl (.inl n))))) (.inl (.inl (.inl (.inl (.inl k)))))) (dall (dimp (dmem (.inr ()) (.inl (.inl (.inl (.inl (.inl (.inl n))))))) (dex (dex (dex (dand (dsucc (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inr ()))) (.inr ())) (dadd (.inl (.inr ())) (.inl (.inr ())) (.inr ()))))))))))))))))))))))

theorem dborelProbability (μ : α) :
    Expressible (M := M) (fun valuation => borelProbability (valuation μ)) :=
  dex (dex (dand (dborelFamily (.inl (.inr ()))) (dand (dgraph (.inl (.inl μ)) (.inl (.inr ())) (.inr ())) (dand (dall (dall (dimp (dmem (.inl (.inr ())) (.inl (.inl (.inl (.inr ()))))) (dimp (dapp (.inl (.inl (.inl (.inl μ)))) (.inl (.inr ())) (.inr ())) (dunitCut (.inr ())))))) (dand (dnormalized (.inl (.inl μ))) (dcountablyAdditive (.inl (.inl μ)) (.inl (.inr ()))))))))

theorem dfairCoin (μ : α) :
    Expressible (M := M) (fun valuation => fairCoin (valuation μ)) :=
  dand (dborelProbability μ) (dall (dall (dimp (dbinary (.inl (.inr ()))) (dimp (dnat (.inr ())) (dex (dex (dex (dex (dex (dand (dcylinder (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl (.inl μ))))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (dand (dzero (.inl (.inl (.inr ())))) (dand (dsucc (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dtwoPower (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inr ())) (drationalValue (.inl (.inl (.inl (.inr ())))) (.inl (.inr ())) (.inr ()))))))))))))))))

theorem dconull (μ E : α) :
    Expressible (M := M) (fun valuation => conull (valuation μ) (valuation E)) :=
  dand (dcantorSubset E) (dex (dex (dand (dborel (.inl (.inr ()))) (dand (dzero (.inr ())) (dand (dapp (.inl (.inl μ)) (.inl (.inr ())) (.inr ())) (dall (dimp (dbinary (.inr ())) (dimp (dnot (dmem (.inr ()) (.inl (.inl (.inl E))))) (dmem (.inr ()) (.inl (.inl (.inr ()))))))))))))

theorem dcomeager (E : α) :
    Expressible (M := M) (fun valuation => comeager (valuation E)) :=
  dand (dcantorSubset E) (dex (dex (dand (dsequenceIn (.inl (.inr ())) (.inr ())) (dand (dall (dall (dimp (dnat (.inl (.inr ()))) (dimp (dapp (.inl (.inl (.inl (.inr ())))) (.inl (.inr ())) (.inr ())) (dnowhereDense (.inr ())))))) (dall (dimp (dbinary (.inr ())) (dimp (dnot (dmem (.inr ()) (.inl (.inl (.inl E))))) (dinUnion (.inl (.inl (.inr ()))) (.inr ())))))))))

theorem dopenCantor (A : α) :
    Expressible (M := M) (fun valuation => openCantor (valuation A)) :=
  dand (dcantorSubset A) (dall (dimp (dmem (.inr ()) (.inl A)) (dex (dand (dnat (.inr ())) (dall (dimp (dbinary (.inr ())) (dimp (dagrees (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dmem (.inr ()) (.inl (.inl (.inl A)))))))))))

theorem dclosedCantor (A : α) :
    Expressible (M := M) (fun valuation => closedCantor (valuation A)) :=
  dand (dcantorSubset A) (dall (dimp (dbinary (.inr ())) (dimp (dnot (dmem (.inr ()) (.inl A))) (dex (dand (dnat (.inr ())) (dall (dimp (dbinary (.inr ())) (dimp (dagrees (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dnot (dmem (.inr ()) (.inl (.inl (.inl A)))))))))))))

theorem ddenseOpen (U : α) :
    Expressible (M := M) (fun valuation => denseOpen (valuation U)) :=
  dand (dopenCantor U) (dall (dall (dimp (dbinary (.inl (.inr ()))) (dimp (dnat (.inr ())) (dex (dex (dand (dbinary (.inl (.inr ()))) (dand (dnat (.inr ())) (dand (dor (deq (.inr ()) (.inl (.inl (.inr ())))) (dmem (.inl (.inl (.inr ()))) (.inr ()))) (dand (dagrees (.inl (.inr ())) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dall (dimp (dbinary (.inr ())) (dimp (dagrees (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dmem (.inr ()) (.inl (.inl (.inl (.inl (.inl U)))))))))))))))))))

theorem dhistory (h n : α) :
    Expressible (M := M) (fun valuation => history (valuation h) (valuation n)) :=
  dex (dand (domega (.inr ())) (dand (dmem (.inl n) (.inr ())) (dgraph (.inl h) (.inl n) (.inr ()))))

theorem dstrategy (s : α) :
    Expressible (M := M) (fun valuation => strategy (valuation s)) :=
  dex (dex (dand (domega (.inl (.inr ()))) (dand (dall (diff (dmem (.inr ()) (.inl (.inr ()))) (dex (dhistory (.inl (.inr ())) (.inr ()))))) (dgraph (.inl (.inl s)) (.inr ()) (.inl (.inr ()))))))

theorem dprefixOf (z h n : α) :
    Expressible (M := M) (fun valuation => prefixOf (valuation z) (valuation h) (valuation n)) :=
  dand (dhistory h n) (dall (dimp (dmem (.inr ()) (.inl n)) (dall (diff (dapp (.inl (.inl h)) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl z)) (.inl (.inr ())) (.inr ()))))))

theorem dfollowsI (z s : α) :
    Expressible (M := M) (fun valuation => followsI (valuation z) (valuation s)) :=
  dall (dimp (dnat (.inr ())) (dex (dex (dex (dand (dadd (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dprefixOf (.inl (.inl (.inl (.inl z)))) (.inl (.inr ())) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl s)))) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl (.inl (.inl z)))) (.inl (.inl (.inr ()))) (.inr ())))))))))

theorem dfollowsII (z s : α) :
    Expressible (M := M) (fun valuation => followsII (valuation z) (valuation s)) :=
  dall (dimp (dnat (.inr ())) (dex (dex (dex (dex (dand (dadd (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (dand (dsucc (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dprefixOf (.inl (.inl (.inl (.inl (.inl z))))) (.inl (.inr ())) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl (.inl s))))) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl (.inl (.inl (.inl z))))) (.inl (.inl (.inr ()))) (.inr ())))))))))))

theorem drow (A r d : α) :
    Expressible (M := M) (fun valuation => row (valuation A) (valuation r) (valuation d)) :=
  dex (dand (dorderedPair (.inr ()) (.inl r) (.inl d)) (dmem (.inr ()) (.inl A)))

end IU822Internal.Code

