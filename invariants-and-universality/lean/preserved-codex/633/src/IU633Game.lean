import IU633Regularity
import IU823Runs
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO.PerfectGame
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {X : M.obj} {s p q : Fn M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

/-- At round n, I presents at least n initial bits. II specifies the next bit. -/
def matchPlay (p q : Fn M) (x : Real M) :=
  ∀ n, n ≤ lo (p n) ∧ Begins (p n) x ∧ bit x (lo (p n)) = bool (q n)
def payoff (X : M.obj) (p q : Fn M) := ∃ x : Real M, M.mem x.v X ∧ matchPlay p q x

theorem matchDef {a b : Γ → Fn M} {y : Γ → Real M} (u : FnV C a) (v : FnV C b) (r : RV C y) :
    D C (fun t => matchPlay (a t) (b t) (y t)) := by
  unfold matchPlay
  apply D.allN
  have n := Num.norm (V.last C)
  have w := u.up.call n
  exact (n.le w.lo).and ((D.allN (r:=fun t : Γ × M.obj => fun i => i < lo (a t.1 (asN M t.2)) →
    bit (y t.1) i = look (a t.1 (asN M t.2)) i)
    ((Num.lt (Num.norm (V.last _)) w.lo.up).imp
      ((r.bit.up.up.call (Num.norm (V.last _))).eq (w.up.look (Num.norm (V.last _)))))).and
    ((r.up.bit.call w.lo).eq (v.up.call n).bool))

def Win (P : Fn M → Fn M → Prop) (who : Prop) := ∃ s : Fn M, Inside s ∧
  ∀ p q : Fn M, Inside p → Inside q →
    (∀ n, if who then p n = s (cp n (history p q n))
       else q n = s (cp (cp n (history p q n)) (p n))) → (P p q ↔ who)

theorem determined (ad : AD M) (P : Fn M → Fn M → Prop)
    (d : ∀ {Δ : Type u} {B : Ctx M Δ} {u v : Δ → Fn M}, FnV B u → FnV B v →
      D B (fun a => P (u a) (v a))) : Win P True ∨ Win P False := by
  have e : D (base M) (fun z => ∃ f g, z = M.ordered f g ∧
      Graph (val M f) f ∧ Graph (val M g) g ∧ P (val M f) (val M g)) := by
    apply D.ex; apply D.ex; apply D.and; · fo
    apply D.and; · fw
    apply D.and; · fw
    exact d (FnV.rd (V.last _).up) (FnV.rd (V.last _))
  let B := M.power (M.power (M.power M.omega))
  obtain ⟨W,w⟩ := sep (cart M B B) e
  have valid (z) (hz : M.mem z W) : ∃ p q, pairPlay (M:=M) p q z := by
    obtain ⟨f,g,e,h,k,_⟩ := ((w _).mp hz).2
    exact ⟨_,_,f,g,h,k,e⟩
  have use {t} (u : Wins M W t) : Win P t := by
    obtain ⟨r,hr,v⟩ := u
    refine ⟨r,hr,fun a b ha hb e => Iff.trans ?_ (v a b ha hb e)⟩
    constructor
    · intro h
      have l := ha.graph
      have j := hb.graph
      exact ⟨_,⟨_,_,l,j,rfl⟩,(w _).mpr
        ⟨(cart_spec (M:=M) _ _ _).mpr ⟨_,_,rfl,graph_bound l,graph_bound j⟩,
          _,_,rfl,by rwa [l.fun_eq],by rwa [j.fun_eq],by rwa [l.fun_eq,j.fun_eq]⟩⟩
    · rintro ⟨_,⟨f,g,h,k,rfl⟩,z⟩
      obtain ⟨u',v',eq,_,_,c⟩ := ((w _).mp z).2
      obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
      rwa [h.fun_eq,k.fun_eq] at c
  exact (ad W valid).imp use use


def Forced (X : M.obj) (who : Prop) := Win (payoff (M:=M) X) who

theorem decideGame (ad : AD M) (X : M.obj) : Forced (M:=M) X True ∨ Forced (M:=M) X False := by
  apply determined ad (payoff X)
  intro Δ B a b u v
  unfold payoff
  apply D.exR
  have r := RV.view (V.last B)
  exact (r.v.mem (V.const _)).and (matchDef u.up v.up r)

theorem run {a b : N M → N M → N M} (u : Step a) (v : Step b) :
    ∃ p q : Fn M, Inside p ∧ Inside q ∧
      ∀ n, p n = a n (history p q n) ∧ q n = b n (history p q n) := by
  let step := fun i h => cp h (cp (a i h) (b i h))
  have sd : Step step := fun i h => h.cp ((u i h).cp (v i h))
  let H := iter 0 step
  have d : Num (base M) (fun t => H (asN M t)) := Num.iter (s:=fun _ => step)
    (Num.const _) (Num.norm (V.root M)) (sd (Num.norm (V.last _).up) (Num.norm (V.last _)))
  let l := fun i => a i (H i)
  let r := fun i => b i (H i)
  have il : Inside l := graph_exists (u (Num.norm (V.root M)) d)
  have ir : Inside r := graph_exists (v (Num.norm (V.root M)) d)
  have ih : Inside H := graph_exists d
  exact ⟨l,r,il,ir,fun i => by
    rw [hist_calc il ir ih (iter_zero _ sd) (iter_succ _ sd) i]; exact ⟨rfl,rfl⟩⟩
end IU633FO.PerfectGame
