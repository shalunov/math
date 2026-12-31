import MartinLR.Recovery.Selected
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

open RR.Internal.Chart RR.Internal.Consumer
variable {B : Real M} {H : Real M → Prop} {R : Real M → Real M → Prop}
variable {F : Real M → M.obj} {obs : Real M → Real M}

def InternalMap (obs : Real M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → RV A (fun t => obs (x t))

def Chosen (F : Real M → M.obj) (R : Real M → Real M → Prop) (obs : Real M → Real M)
    (i : N M) (y : Real M) :=
  ∃ m, Least R (fun z => ¬level y i 0 z) m ∧ MartinLof y m ∧ Witness F y m (obs m)

theorem witnessD (f : DegreeMap F) {x m z : Γ → Real M}
    (a : RV A x) (l : RV A m) (o : RV A z) :
    D A (fun t => Witness F (x t) (m t) (z t)) := by
  unfold Witness
  apply D.exR
  apply D.exR
  apply D.exN
  let r := (RV.view (V.last A)).up.up
  let w := (RV.view (V.last A.up)).up
  let i := Num.norm (V.last A.up.up)
  exact ((f.1.graph a.up.up.up).eq (V.degree r)).and
    ((D.TLe w ((a.join l).up.up.up)).and (testsD r w o.up.up.up i))

theorem chosenD (f : DegreeMap F) (r : BiRegion M R) (v : InternalMap obs) :
    ChoiceDef M (Chosen F R obs) := by
  intro Γ A i x n a
  apply D.exR
  let m := RV.view (V.last A)
  apply D.and _ ((mlD a.up m).and (witnessD f a.up m (v m)))
  apply D.and (levelDef a.up n.up (Num.const _) m).neg
  apply allR
  let z := RV.view (V.last A.up)
  exact (levelDef a.up.up n.up.up (Num.const _) z).neg.imp (r m.up z)

theorem choose_index (h : MarkAt R y m) (w : Witness F y m (obs m)) :
    ∃ i, Chosen F R obs i y := by
  obtain ⟨r,P,⟨U,d,e⟩,a⟩ := h
  obtain ⟨f,u,v⟩ := uniform_of_le d
  obtain ⟨i,t⟩ := program_of_stream u v
  refine ⟨i,m,?_,r,w⟩
  have j : (fun z => ¬level y i 0 z) = P :=
    funext fun z => propext (by rw [t,e])
  rw [j]
  exact a

theorem graph_code {g : Real M → Real M} (h : Selected P g) (i : N M) :
    ∃ U, EffectivelyClosed U (fun z => ¬level (g (evenPart z)) i 0 (oddPart z)) := by
  let D := fun z => level (g (evenPart z)) i 0 (oddPart z)
  have d : Region M D := by
    obtain ⟨s,u,e⟩ := h.strategy
    intro Γ A z w
    unfold D
    rw [e]
    exact levelDef (outcomeD u (evenD w)) (Num.const _) (Num.const _) (oddD w)
  have o : Overt D := by
    intro z j
    obtain ⟨q,a⟩ := (level_iff_trials ..).mp j
    obtain ⟨k,v⟩ := trial_join_local _ _ _ _ _ a
    refine ⟨ev k,fun t e => (level_iff_trials ..).mpr ⟨q,?_⟩⟩
    exact v _ _ (h.continuous (split_agree e).1) (split_agree e).2
  obtain ⟨U,e⟩ := solo_open d o
  exact ⟨U,U,TLe.refl _,fun z => not_congr (e z).symm⟩

theorem select_witness (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (r : BiRegion M R) (v : InternalMap obs) (antiR : ∀ a b, R a b → R b a → a = b)
    (c : FirstJump.Internal.Shifted.Cofinal
      (fun y => ∃ m, MarkAt R y m ∧ Witness F y m (obs m))) :
    ∃ x H, EffectivelyClosed x H ∧ (∀ t, ∃ m, Fiber H t m) ∧
      ∀ t m, TLe x t → Least R (Fiber H t) m → MartinLof t m ∧ Witness F t m (obs m) := by
  have p : FirstJump.Internal.Shifted.Cofinal (fun y => ∃ i, Chosen F R obs i y) := by
    intro b
    obtain ⟨y,q,m,h,w⟩ := c b
    exact ⟨y,q,choose_index h w⟩
  obtain ⟨i,g,h⟩ := select_countable ad dc (chosenD f r v) p
  obtain ⟨U,d⟩ := graph_code h i
  obtain ⟨a,e⟩ := h.same
  let H := fun z => ¬level (g (evenPart z)) i 0 (oddPart z)
  have eq (t) : Fiber H t = (fun z => ¬level (g t) i 0 z) := by
    funext z
    simp only [Fiber,H,even_join,odd_join]
  refine ⟨join U a,H,ec_mono d (join_l _ _),?_,?_⟩
  · intro t
    obtain ⟨m,l,_⟩ := h.member t
    exact ⟨m,by rw [eq];exact l.1⟩
  intro t m b l
  rw [eq] at l
  obtain ⟨z,u,j,w⟩ := h.member t
  have same := antiR _ _ (u.2 _ l.1) (l.2 _ u.1)
  subst z
  obtain ⟨y,W,n,Fy,s,k⟩ := w
  have q := e t ((join_r _ _).trans b)
  exact ⟨random_down (h.above _) j,y,W,n,(f.2.2 _ _ q).trans Fy,
    s.trans (join_le (((degree_eq _ _).mp q).2.trans (join_l _ _)) (join_r _ _)),k⟩

theorem cofinal_projection (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (growth : OnCone (Raises F)) (r : BiRegion M R) (v : InternalMap obs)
    (antiR : ∀ a b, R a b → R b a → a = b)
    (c : FirstJump.Internal.Shifted.Cofinal
      (fun y => ∃ m, MarkAt R y m ∧ Witness F y m (obs m))) :
    ∃ H, OnCone (fun b => EffectivelyClosed b H ∧
      ∀ B, Coordinates B → (∃ m, Envelope b B H m) ∧
        ∀ m, Least R (Envelope b B H) m →
          AE (fun t => Regular B t ∧ MarkAt R (present b B t) m ∧
            ∀ r, F (present b B t) = degree r →
              ∃ i w, NearFull (ProjectedRow b B m (obs m) r i) w)) := by
  obtain ⟨x,H,d,l,a⟩ := select_witness ad dc f r v antiR c
  obtain ⟨z,p⟩ := shifted_projection ad dc f growth d a
  exact ⟨H,join x z,fun b u => ⟨ec_mono d ((join_l _ _).trans u),fun B h =>
    ⟨envelope_ne h l,p b ((join_r _ _).trans u) B h⟩⟩⟩

end MartinLR.Recovery
