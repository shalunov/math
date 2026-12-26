import IU892PushMeasure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)
variable {Q X' L Y D' : X}

open IU823FO (leP leQ ll ltS Sle nlt split_lt total refl next trans tll llt)
variable {o r p q l E D₀ ν κ : X}

section
open IU823FO IU821FO
theorem relative_card {M : Model.{u}} {a n : N M} {P : N M → Prop} (h : Card P a)
    (sub : ∀ u, P u → IU821FO.Level n u) :
    ∃ r, Card (fun u => IU821FO.Level n u ∧ ¬ P u) r ∧ plus a r = pow n := by
  have p : LocalPred M P := by
    obtain ⟨u,_,list⟩ := h
    intro Γ A i z
    simp only [list]
    apply IU823FO.D.exN
    let l := Num.norm (IU823FO.V.last A)
    exact (l.lt (Num.const a)).and ((Num.val (IU823FO.V.const u) l).eq z.up)
  obtain ⟨r,hr,_⟩ := minus_count (level_count n) p (fun v => levelD (Num.const n) v)
  refine ⟨r,hr,(Card.add (T:=IU821FO.Level n) h hr (fun _ x y => y.2 x) ?_).eq (level_count n)⟩
  intro x
  exact ⟨fun l => (Classical.em (P x)).imp_right fun t => ⟨l,t⟩,
    fun v => v.elim (sub _) And.left⟩
end

include hc in
theorem level_borel {P : N B → Prop} {n : N B}
    (u : Region c (fun x => P (IU821FO.Cyl (bits Z hw x) n)) a) : BorelSet a c w := by
  apply open_borel Z hw hc
  obtain ⟨b,hb,g⟩ := hc
  refine ⟨fun x h => ((u x).mp h).1,?_⟩
  intro x e
  obtain ⟨xc,p⟩ := (u x).mp e
  have hx := (g x).mp xc
  obtain ⟨s,hs,r⟩ := BM.restrict_script Z hx (hw.closed Z n.ok)
  refine ⟨s,⟨b,n.v,hb,n.ok,hs⟩,r,fun y yc sy => (u y).mpr ⟨yc,?_⟩⟩
  change P (IU821FO.Cyl (bits Z hw y) n)
  rw [← IU821FO.cyl_eq (sub_agree Z hw hx ((g y).mp yc) hb n hs r sy)]
  exact p

include hc hm in
theorem level_cap (ck : Closed k c w) (atom : NoPointMass mu k c w) (fine : Fine mu k w)
    (H : Distribution Z hw mu c k d f) (push : Push mu ν f c w)
    (n m : N B) (P : N B → Prop) (h : IU821FO.Card P m)
    (r : Region c (fun x => P (IU821FO.Cyl (bits Z hw x) n)) a) :
    ¬ PositiveAt ν a m.v (pow n).v := by
  obtain ⟨u,_,list⟩ := h
  obtain ⟨t,part,bound⟩ := listed_bound Z hw hc hm ck atom fine H u n m
  have pre : Pre f a t := by
    intro x
    constructor
    · intro xt
      obtain ⟨y,g⟩ := H.graph.total (part.1 _ xt)
      exact ⟨y,g,(r _).mpr ⟨H.graph.range g,(list _).mpr ((part.2 _ _ g).mp xt)⟩⟩
    rintro ⟨y,g,e⟩
    exact (part.2 _ _ g).mpr ((list _).mp ((r _).mp e).2)
  rintro ⟨v,e,h⟩
  exact bound ⟨v,(push.2 _ _ (level_borel Z hw hc r) pre v).mp e,h⟩

#print axioms relative_card
#print axioms level_cap
end IU892Transfer
