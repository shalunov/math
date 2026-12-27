import YuBorelField

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

variable {P₀ : Real M → Real M → Prop}

/-- A total Borel field. Its mass and containment claims apply exactly where
the original section is positive, including proper Borel chart domains. -/
theorem inner_open (dc : DC M) (b : Coded (sq M) (fun p => P₀ p.1 p.2)) :
    ∃ g, RealMap g ∧ ∀ x, Positive (P₀ x) →
      (∃ d a, a < pow d ∧ Cap (g x) d a) ∧ ∀ y, ¬OpenAt (g x) 0 y → P₀ x y := by
  obtain ⟨F,G,u,v,p,q,h⟩ := collect dc (R:=fun _ => P₀) (joint_code b)
    (fun _ => borel_regular dc b) S (graph_exists (Num.norm (V.root M)).s)
  let R := fun i x => ¬Cap (F i x) (S i) 1
  let m := fun x => minim (fun i => R i x)
  let g := fun x => G (m x) x
  have defn : ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {r : Γ → Real M},
      Num A i → RV A r → D A (fun z => R (i z) (r z)) :=
    fun n x => (capD (u n x) n.s (Num.const _)).neg
  have code : RealMap g := by
    refine ⟨real_graph ?_,fun j => ?_⟩
    · intro Γ A r t
      exact p (minD (P:=fun z i => R i (r z)) (defn (Num.norm (V.last _)) t.up)) t
    apply whole
    exact least_read dc (R:=fun i z => R i (view M z))
      (S₀:=fun i z => bit (G i (view M z)) j = 1)
      (fun i z => defn i (RV.view z))
      (fun i z => (bitD (p i (RV.view z)) (Num.const _)).eq (Num.const _))
      (fun i => (((input dc).comp dc (v i)).cap dc (S i) 1).neg)
      (fun i => ((input dc).comp dc (q i)).coord j)
  refine ⟨g,code,fun x a => ?_⟩
  have t : ∃ i, R i x := by
    apply Classical.byContradiction
    intro e
    exact a (fun i => ⟨F i x,not_not.mp (fun c => e ⟨i,c⟩),fun y => ((h i x).2 y).1⟩)
  have r : R (m x) x := (min_spec (P:=fun i => R i x) (fun n => defn n (RV.const _)) t).1
  exact ⟨gap_of_heavy (h (m x) x).1 r,fun y e => not_not.mp (fun s => e (((h (m x) x).2 y).2 s))⟩

theorem random_cone_law (dc : DC M) {g : Real M → Real M} (z : ∀ x, MartinLof x (g x)) :
    ConeLaw g := by
  intro A _ b hi
  constructor
  · rintro ⟨c,t⟩
    have p : Positive (fun y : Real M => M.mem y.v A) := by
      intro h
      obtain ⟨a,k⟩ := fixed_null (F:=A) dc h
      exact k _ (join_l a c) _ (z _) (t _ (join_r a c))
    let R := fun _ y : Real M => M.mem y.v A
    have e : Coded (sq M) (fun v => R v.1 v.2) :=
      on_square (R:=R) (((right dc).asChart dc).pull dc (to_borel _ b))
    obtain ⟨_,_,w⟩ := inner_open dc (P₀:=R) e
    obtain ⟨⟨_,_,l,m⟩,v⟩ := w c p
    exact (closed_test dc g z l m A hi v).1
  rintro ⟨D,_,v,p⟩
  exact (cone_test_of_null_side dc g z A D v).2 p

theorem Y_implies_B (dc : DC M) (y : Yu M) : BTest M := by
  obtain ⟨g,b,i,z⟩ := y
  exact ⟨g,b,i,random_cone_law dc z⟩

end IU8114.Transport
