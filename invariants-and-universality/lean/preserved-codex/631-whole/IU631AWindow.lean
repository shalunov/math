import IU631AThree
open IU16410 IU823FO IU633FO Classical
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU631Arbitrary
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {n k : N M} {A B D₀ K P X Y T U R F g f t x y z : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000


/-- On a single interval every n-set qualifies. On the partition branch n = 3,
so having three tags in a window means exactly that it contains the set. -/
def Window (n : N M) (K P T : M.obj) :=
  Size n K T ∧ ∃ I, M.mem I P ∧ M.sub T I

def Args (n : N M) (K P a : M.obj) :=
  ∃ r T, M.mem r (cantor M) ∧ Window n K P T ∧ a = M.ordered r T

def Rule (n : N M) (K P f : M.obj) :=
  graph M.mem f (Args n K P) (fun γ => M.mem γ K) ∧
    ∀ B, full M.mem B K → ∀ γ, M.mem γ K →
      ∃ r T, M.mem r (cantor M) ∧ Window n B P T ∧ app M.mem f (M.ordered r T) γ

theorem rule3 (h : Rule (three M) K P f) : OpenWindowRule3 K P f := by
  have e : Size (three M) = triple M.mem :=
    funext fun _ => funext fun _ => propext ⟨sizeThree,threeSize⟩
  unfold Rule Args Window at h
  rw [e] at h
  exact ⟨h.1,fun B hb => h.2 B (from33 hb)⟩

theorem argsSet (n : N M) (K P : M.obj) :
    ∃ S, ∀ a, M.mem a S ↔ Args n K P a := by
  obtain ⟨D,hD⟩ := sizeSet n K
  obtain ⟨E,hE⟩ := sep (M:=M) D (p:=fun T => ∃ I, M.mem I P ∧ M.sub T I)
    (by unfold Sets.sub; fo)
  refine ⟨cart M (cantor M) E,fun a => ?_⟩
  rw [cart_spec]
  unfold Args Window
  simp only [hE,hD]
  exact exists_congr fun _ => exists_congr fun _ => and_comm.trans
    (by exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩)

def enumAt (n : N M) (K X t : M.obj) :=
  InjTuple M n K t ∧ ran n t = X

def leastTable (n : N M) (K X : M.obj) := pick M.empty fun t =>
  enumAt n K X t ∧ ∀ u, enumAt n K X u → ¬ Before M n u t

theorem leastV {a : Γ → M.obj} (n : N M) (K : M.obj) (h : V C a) :
    V C (fun p => leastTable n K (a p)) := by
  obtain ⟨I,k⟩ := inj_set M n K
  have e (x t : M.obj) : enumAt n K x t ↔ M.mem t I ∧ ran n t = x := by rw [k]; rfl
  unfold leastTable
  apply V.pick (V.const _)
  simp only [e]
  unfold Before ran
  repeat' first | fo1 | with_reducible apply imgDef

theorem leastE (hk : M.Ordinal K) (s : Size n K X) :
    enumAt n K X (leastTable n K X) := by
  obtain ⟨I,k⟩ := inj_set M n K
  obtain ⟨D,d⟩ := sep (M:=M) I (p:=fun t => ran n t = X) ((ranV n).eq (V.const X))
  have e (t) : M.mem t D ↔ enumAt n K X t := by rw [d,k]; rfl
  obtain ⟨t,a,h⟩ := fromSize s
  obtain ⟨u,hu,min⟩ := slot_min (n:=n) hk (S:=D) (fun z hz => ((e z).mp hz).1.1)
    ⟨t,(e t).mpr ⟨a,M.ext _ _ fun z => (ranE n t _).trans (h z).symm⟩⟩
  have top : enumAt n K X u ∧ ∀ v, enumAt n K X v → ¬ Before M n v u :=
    ⟨(e _).mp hu, fun _ p => min _ ((e _).mpr p)⟩
  have eq : leastTable n K X = u := by
    apply pick_spec (p:=fun t => enumAt n K X t ∧ ∀ v, enumAt n K X v → ¬ Before M n v t) top
    intro v hv
    rcases slot_linear hk hv.1.1.1 top.1.1.1 with g|l|l
    · exact g
    · exact (top.2 _ hv.1 l).elim
    · exact (hv.2 _ top.1 l).elim
  rw [eq]
  exact top.1

def left (M : Model.{u}) (z : M.obj) := pick M.empty fun a => ∃ b, z = M.ordered a b
theorem leftE (x y : M.obj) : left M (M.ordered x y) = x := by
  apply pick_spec (p:=fun a => ∃ b, M.ordered x y = M.ordered a b) ⟨y,rfl⟩
  rintro _ ⟨_,e⟩
  exact (op_inj (M:=M) e).1.symm
theorem leftV {x : Γ → M.obj} (v : V C x) : V C (fun a => left M (x a)) := by
  unfold left
  apply V.pick (V.const _)
  fo

theorem fallback {R : M.obj → Prop} (d : M.mem x A) (b : ∀ y, R y → M.mem y A) :
    M.mem (pick x R) A := by
  rcases (pick_iff x R _).mp rfl with h|⟨e,_⟩
  · exact b _ h.1
  · rwa [e]

end IU631Arbitrary
