import IU892DyadicCredit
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

theorem stage_step (hf : Graph F w) (hs : Succ j i) (e : Get F i b)
    (ha : Stage a z F i) (hv : Stage v z F j) : JoinSet v a b := by
  intro x
  rw [hv x,ha x]
  constructor
  · rintro (xz|⟨p,r,pj,m,xv⟩)
    · exact .inl (.inl xz)
    rcases (hs p).mp pj with h|rfl
    · exact .inl (.inr ⟨p,r,h,m,xv⟩)
    exact .inr (hf.2.2 _ _ _ m e ▸ xv)
  rintro ((xz|⟨p,r,pi,m,xv⟩)|xb)
  · exact .inl xz
  · exact .inr ⟨p,r,(hs p).mpr (.inl pi),m,xv⟩
  exact .inr ⟨i,b,BM.succ_hit hs,e,xb⟩

include Z hw hc hm in
theorem stage_credit (m : N B) (hz : EmptySet z) (hf : Graph F w)
    (pad : ∀ j b, Get F j b → j ∈ₘ m.v → EmptySet b)
    (bo : ∀ j b, Get F j b → BorelSet b c w)
    (cost : ∀ i : N B, ∀ b, Get F i.v b → Budget mu b (pow (S i)).v)
    (hg : Graph G w) (st : ∀ j b, Get G j b → Stage b z F j ∧ BorelSet b c w)
    (i : N B) (mi : m ≤ i) (e : Get G i.v a) :
    Credit mu a w (1 : N B).v (pow i).v (pow m).v := by
  obtain ⟨W,hW,g⟩ := powers Z hw
  have start (u p : X) (d : Get G m.v u) (r : Get W m.v p) :
      Credit mu u w (1 : N B).v p (pow m).v := by
    obtain rfl := hW.2.2 _ _ _ r (g m)
    have empty : EmptySet u := by
      intro x xu
      rcases ((st _ _ d).1 x).mp xu with xz | ⟨_,_,jl,f,xb⟩
      · exact hz _ xz
      exact pad _ _ f jl _ xb
    refine (credit_read Z hw _ _).mpr ⟨0,null_avoid hm (empty_closed_null Z hw hc hm empty).2,?_⟩
    exact .inl (times_one _)
  refine hw.induct Z (fun v => (v (param m.v) = v arg ∨ v (param m.v) ∈ₘ v arg) →
    ∀ u p, Get (v (param G)) (v arg) u → Get (v (param W)) (v arg) p →
    Credit (v (param mu)) u (v (param w)) (v (param (1 : N B).v)) p (v (param (pow m).v)))
    (by apply D.imp; apply D.disj; apply D.eq; apply D.atom; apply D.all; apply D.all
        apply D.imp; apply D.Get; apply D.imp; apply D.Get; apply creditD) ?_ ?_ i.v i.ok
    (mi.imp_left (congrArg N.v)) a _ e (g i)
  · intro v ev h
    change m.v = v ∨ m.v ∈ₘ v at h
    obtain rfl := h.resolve_right (ev _)
    exact start
  intro j l jw sl ih h v p d r
  change m.v = l ∨ m.v ∈ₘ l at h
  rcases h with rfl|ml
  · exact start v p d r
  let u : N B := ⟨j,jw⟩
  have l' : l = (S u).v := BM.succ_eq Z sl (canonicalSucc Z w j)
  subst l
  obtain rfl := hW.2.2 _ _ _ r (g (S u))
  obtain ⟨a',e'⟩ := hg.2.1 j jw
  obtain ⟨b,y⟩ := hf.2.1 j jw
  have pre := ih ((sl _ |>.mp ml).symm) _ _ e' (g u)
  exact credit_next Z hw hm u (pow m) (st _ _ e').2 (bo j b y)
    (stage_step hf sl y (st _ _ e').1 (st _ _ d).1) pre (cost u b y)

#print axioms stage_credit
end IU892Transfer
