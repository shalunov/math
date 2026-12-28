import IU13BSafetySecond

namespace IU13B.ModelBT.Wadge.Safety
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {D E F G H I J R S T U V A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

/-! The two features of a homogeneous representation needed for
the projection theorem. The rows are sets of lifted states of D.
Along a positive play, any internally chosen family of large sets
has a coherent lift. The hypotheses contain no winning strategies. -/
def Decides (M : ZFCModel.{0}) (D μ : M.obj) :=
  ∀ z, Shape M M.omega z False →
    ∀ f g, M.sub f D → complement M D f g → M.atPair μ z f ∨ M.atPair μ z g

def Lifts (M : ZFCModel.{0}) (D L R p H U V W A μ : M.obj) :=
  ∀ x e u v, real M x → real M e → real M u → real M v → M.sub u e → M.sub v e →
    winII M M.omega W A x e u v →
    ∀ T F, (∀ z, M.mem z T ↔ Shape M M.omega z False) → M.Map F T (M.power D) →
      (∀ z, M.mem z T → M.atPair μ z (M.app F z)) →
      ∃ b, Path M D L R p x b ∧ Tracks M H U V b e u v ∧
        ∀ i, M.mem i M.omega → ∀ z, View M i i x e u v z → M.mem (M.app b i) (M.app F z)

theorem decide_table {μ : M.obj} (d : Decides M D μ) (s : M.sub f D) :
    ∃ T S F, (∀ z, M.mem z T ↔ Shape M M.omega z False) ∧
      token M M.omega S False ∧ M.Map F T (M.power D) ∧
      (∀ z, M.mem z T → M.atPair μ z (M.app F z)) ∧
      ∀ z, M.mem z T → ∀ q, M.mem q (M.app F z) → (M.mem z S ↔ M.mem q f) := by
  obtain ⟨T,t,k⟩ := boards M False
  have e (z) : M.mem z T ↔ Shape M M.omega z False := ⟨shape_iff.mp t _,k _⟩
  obtain ⟨g,c⟩ := M.cut D (M.env f) (fun r => ¬M.mem (r 0) (r 1)) (by int16410)
  change complement M D f g at c
  obtain ⟨S,h⟩ := M.cut T (push μ (M.env f))
    (fun r => M.atPair (r 1) (r 0) (r 2)) (by int16410)
  change ∀ z, M.mem z S ↔ M.mem z T ∧ M.atPair μ z f at h
  obtain ⟨Q,w⟩ := M.relate T (M.power D) (push S (push f (M.env g)))
    (fun r => (M.mem (r 0) (r 2) ∧ r 1 = r 3) ∨ (¬M.mem (r 0) (r 2) ∧ r 1 = r 4)) (by int16410)
  change M.Rel T (M.power D) Q (fun z y => (M.mem z S ∧ y = f) ∨ (¬M.mem z S ∧ y = g)) at w
  obtain ⟨F,m,a⟩ := select w (fun z _ => by
    by_cases l : M.mem z S
    · exact ⟨f,(M.laws.power_spec _ _).mpr s,.inl ⟨l,rfl⟩⟩
    exact ⟨g,(M.laws.power_spec _ _).mpr (fun _ j => ((c _).mp j).1),.inr ⟨l,rfl⟩⟩)
  refine ⟨T,S,F,e,shape_iff.mpr (fun _ v => (e _).mp ((h _).mp v).1),m,?_,?_⟩
  · intro z hz
    rcases a z hz with ⟨r,b⟩|⟨r,b⟩ <;> rw [b]
    · exact ((h _).mp r).2
    exact (d z ((e _).mp hz) _ _ s c).resolve_left (fun u => r ((h _).mpr ⟨hz,u⟩))
  intro z hz q hq
  rcases a z hz with ⟨r,b⟩|⟨r,b⟩ <;> rw [b] at hq
  · exact iff_of_true r hq
  exact iff_of_false r ((c _).mp hq).2

theorem winning_first {μ : M.obj} (d : Decides M D μ) (a : Lifts M D L R p H U V W A μ)
    (z : Trap M D L R Z f) (hp : M.mem p Z) : ∃ S, winsI M W A S := by
  obtain ⟨T,S,F,t,s,m,l,g⟩ := decide_table d (f := f) (fun _ h => z.1 _ (z.2.1 _ h))
  refine ⟨S,s,?_⟩
  intro x e u v hx he hu hv su sv play win
  obtain ⟨b,path,_,h⟩ := a x e u v hx he hu hv su sv win T F t m l
  apply obstruct z hp path
  intro i hi
  obtain ⟨w,r⟩ := view_exists hi hi x e u v
  have wt := (t w).mpr (view_shape r hi (.inr ⟨id,rfl⟩) su sv)
  exact (play i hi).trans ((at_view S r).trans (g w wt _ (h i hi w r)))

theorem projection {μ : M.obj} (hp : M.mem p D) (d : Decides M D μ)
    (a : Lifts M D L R p H U V W A μ) (k : Projects M D L R p H U V W A) :
    determined M W A := by
  rcases dichotomy hp L R with ⟨_,_,z,h⟩|⟨_,y,h⟩
  · exact .inl (winning_first d a z h)
  exact .inr (winning_second k y h)

end IU13B.ModelBT.Wadge.Safety
