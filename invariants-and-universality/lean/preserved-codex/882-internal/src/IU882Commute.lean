import IU882Transport
import IU882Diagonal
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {X Y U W : M.obj}

/-- Both quantifier orders for every internal relation. -/
def Commutes (M : Model.{u}) (U : M.obj) :=
  ∀ H, (Big M U fun x => Big M U fun y => M.atPair H x y) ↔
    (Big M U fun y => Big M U fun x => M.atPair H x y)

theorem big_congr {p q} (h : Ultra M X U)
    (e : ∀ x, M.mem x X → (p x ↔ q x)) : Big M U p ↔ Big M U q :=
  ⟨fun t => h.mono t fun x a => (e x a).mp,fun t => h.mono t fun x a => (e x a).mpr⟩

theorem big_pull {f} (u : Ultra M X U) (w : Ultra M Y W) (m : Maps M X Y f)
    (e : ∀ A, M.sub A Y → (M.mem A W ↔ M.mem (inv M X f A) U))
    {p : M.obj → Prop} (d : D (base M) p) :
    Big M W p ↔ Big M U (fun x => p (read M f x)) := by
  obtain ⟨A,h⟩ := sep Y d
  have s : M.sub A Y := fun x a => ((h x).mp a).1
  have a := big_congr (p:=p) (q:=fun x => M.mem x A) w
    (fun x l => by rw [h,and_iff_right l])
  rw [a,w.big_iff s,e A s,← u.big_iff (inv_sub _ _ _)]
  exact big_congr u fun x l => by rw [inv_spec,h,and_iff_right l,and_iff_right (m.2 x l)]

theorem realize_relation (X : M.obj) (p : M.obj → M.obj → Prop)
    (d : D (base M) (fun z => p (First M z) (Second M z))) :
    ∃ H, ∀ x y, M.mem x X → M.mem y X → (M.atPair H x y ↔ p x y) := by
  obtain ⟨H,h⟩ := sep (M.power (M.power (M.sUnion (M.pair X X)))) d
  exact ⟨H,fun x y a b => by
    rw [IU16410.Sets.atPair,h,first_ord,second_ord,and_iff_right (pair_bound a b)]⟩

theorem Commutes.test (h : Commutes M U) (u : Ultra M X U)
    (p : M.obj → M.obj → Prop)
    (d : D (base M) (fun z => p (First M z) (Second M z))) :
    (Big M U fun x => Big M U fun y => p x y) ↔
    (Big M U fun y => Big M U fun x => p x y) := by
  obtain ⟨H,e⟩ := realize_relation X p d
  exact (big_congr u (fun x a => big_congr u (fun y b => e x y a b))).symm.trans
    ((h H).trans (big_congr u (fun y b => big_congr u (fun x a => e x y a b))))

theorem pull_twice {f} (u : Ultra M X U) (w : Ultra M Y W) (m : Maps M X Y f)
    (e : ∀ A, M.sub A Y → (M.mem A W ↔ M.mem (inv M X f A) U))
    (p : M.obj → M.obj → Prop)
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {a b : Γ → M.obj}, V A a → V A b →
      D A (fun t => p (a t) (b t))) :
    (Big M W fun x => Big M W fun y => p x y) ↔
      Big M U fun x => Big M U fun y => p (read M f x) (read M f y) := by
  apply Iff.trans (big_pull u w m e (p:=fun x => Big M W (p x))
    (dBig W (d (V.root _).up (V.last _))))
  exact big_congr u fun _ _ => big_pull u w m e (d (V.const _) (V.root _))

theorem Commutes.image (h : Commutes M U) (u : Ultra M X U) (w : Ultra M Y W)
    (p : Projects M X U Y W) : Commutes M W := by
  obtain ⟨f,m,e⟩ := p
  intro H
  exact (pull_twice u w m e (M.atPair H) (fun a b => (a.ord b).mem (V.const H))).trans
    ((h.test u (fun x y => M.atPair H (read M f x) (read M f y))
      ((((V.const f).rd (vFirst (V.root M))).ord
        ((V.const f).rd (vSecond (V.root M)))).mem (V.const H))).trans
     (pull_twice u w m e (fun y x => M.atPair H x y)
       (fun b a => (a.ord b).mem (V.const H))).symm)

def Below (M : Model.{u}) (a b : M.obj) :=
  ∃ x y : Real M, a = degree x ∧ b = degree y ∧ TLe x y
theorem below_iff (x y : Real M) :
    Below M (degree x) (degree y) ↔ TLe x y := by
  refine ⟨?_,fun k => ⟨x,y,rfl,rfl,k⟩⟩
  rintro ⟨a,b,h,k,l⟩
  exact ((degree_eq _ _).mp h).1.trans (l.trans ((degree_eq _ _).mp k).2)

theorem cone_big (u : Ultra M (Deg M) U) (h : Martin M U) {p}
    (d : D (base M) p) :
    Big M U p ↔ ∃ b : Real M, ∀ x, TLe b x → p (degree x) := by
  obtain ⟨A,k⟩ := sep (Deg M) d
  have sub : M.sub A (Deg M) := fun x l => ((k _).mp l).1
  rw [big_congr (q:=fun d => M.mem d A) u (fun x s => by rw [k,and_iff_right s]),
    u.big_iff sub,h A sub]
  exact exists_congr fun b => forall_congr' fun x => imp_congr_right fun _ =>
    (k _).trans (and_iff_right ((deg_spec _).mpr ⟨_,rfl⟩))

/-- On the relation d ≤ₜ e the two quantifier orders disagree. -/
theorem martin_asymmetric (u : Ultra M (Deg M) U) (h : Martin M U) : ¬ Commutes M U := by
  intro c
  have t := c.test u (Below M)
    (by unfold Below; repeat' first | with_reducible apply vFirst | with_reducible apply vSecond | fo882)
  have l := t.mp (u.all fun d hd => by
    obtain ⟨a,rfl⟩ := (deg_spec _).mp hd
    apply (cone_big u h (by unfold Below; iq)).mpr
    exact ⟨a,fun x k => (below_iff a x).mpr k⟩)
  obtain ⟨d,hd,k⟩ := u.witness l
  obtain ⟨b,rfl⟩ := (deg_spec _).mp hd
  obtain ⟨a,ha⟩ := (cone_big u h (p:=fun x => Below M x (degree b))
    (by unfold Below; iq)).mp k
  obtain ⟨y,hy⟩ := escape b
  exact hy ((join_r a y).trans ((below_iff _ b).mp (ha _ (join_l a y))))
end IU882
