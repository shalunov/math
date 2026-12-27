import IU611FusionTheorem

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def Under (M : Sets.{u}) (f p i j k : M.obj) :=
  ∀ x y, x = M.ordered i j → M.mem x p → M.atPair f x y → M.mem y k

theorem boundedRow (g : GraphOn M f b) (p i : M.obj) (_sub : M.sub p b)
    (finite : ∀ x, M.mem x p → M.mem (M.app f x) M.omega)
    (hn : M.mem n M.omega) : ∃ k, M.mem k M.omega ∧ ∀ j, M.mem j n → Under M f p i j k := by
  suffices ∀ n, M.mem n M.omega → ∃ k, M.mem k M.omega ∧
      ∀ j, M.mem j n → Under M f p i j k from this _ hn
  refine induct (P:=fun n => ∃ k, M.mem k M.omega ∧ ∀ j, M.mem j n → Under M f p i j k) ?_ ?_ ?_
  · apply L.D.unary;unfold Under;repeat' foStep
  · exact ⟨_,z.infinity.1.1,fun _ m => False.elim (z.empty_spec _ m)⟩
  rintro j _ ⟨k,hk,bound⟩
  by_cases u : M.mem (M.ordered i j) p
  · obtain ⟨a,ha,r,s⟩ := maxNat hk (z.infinity.1.2 _ (finite _ u))
    refine ⟨_,ha,?_⟩
    intro l m x y e mx t
    rcases succMem.mp m with m|rfl
    · exact r _ (bound _ m _ _ e mx t)
    rw [(val g t).2,e]
    exact s _ (succMem.mpr (.inr rfl))
  refine ⟨_,hk,?_⟩
  intro l m x y e mx t
  rcases succMem.mp m with m|rfl
  · exact bound _ m _ _ e mx t
  exact False.elim (u (e ▸ mx))

theorem boundedRows (g : GraphOn M f b) (sub : M.sub p b)
    (finite : ∀ x, M.mem x p → M.mem (M.app f x) M.omega)
    (hn : M.mem n M.omega) (hm : M.mem m M.omega) :
    ∃ k, M.mem k M.omega ∧ ∀ i j, M.mem i n → M.mem j m → Under M f p i j k := by
  suffices ∀ n, M.mem n M.omega → ∃ k, M.mem k M.omega ∧
      ∀ i j, M.mem i n → M.mem j m → Under M f p i j k from this _ hn
  refine induct (P:=fun n => ∃ k, M.mem k M.omega ∧
    ∀ i j, M.mem i n → M.mem j m → Under M f p i j k) ?_ ?_ ?_
  · apply L.D.unary;unfold Under;repeat' foStep
  · exact ⟨_,z.infinity.1.1,fun _ _ m => False.elim (z.empty_spec _ m)⟩
  rintro i _ ⟨k,hk,bound⟩
  obtain ⟨l,hl,line⟩ := boundedRow g p i sub finite hm
  obtain ⟨a,ha,r,s⟩ := maxNat hk hl
  refine ⟨_,ha,?_⟩
  intro q j u v x y e mx t
  rcases succMem.mp u with m|rfl
  · exact r _ (bound _ _ m v _ _ e mx t)
  exact s _ (line _ v _ _ e mx t)

end IU611.Fusion
