import YuInner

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

open Exit
variable {P₀ : Real M → Real M → Prop}

def TreeField (T : Real M → Real M) (P : Real M → Real M → Prop) :=
  RealMap T ∧
  (∀ x y m n, m ≤ n → bit (T x) (Cyl y n) = 1 → bit (T x) (Cyl y m) = 1) ∧
  ∀ x, Positive (P x) → (∃ d a, a < pow d ∧ Cap (treeOpen (T x)) d a) ∧
    ∀ y, (∀ n, bit (T x) (Cyl y n) = 1) → P x y

theorem positive_trees (dc : DC M) (b : Coded (sq M) (fun p => P₀ p.1 p.2)) :
    ∃ T, TreeField T P₀ := by
  obtain ⟨g,h,v⟩ := inner_open dc (P₀:=P₀) b
  let p := fun x w => ¬stage (g x) 0 (lo w) (sample w)
  have d : RuleIn p := fun x w => (stageD (h.apply x) (Num.const _) w.lo (sampleD w)).neg
  have m : RealMap (form p) := form_map d fun w =>
    whole (P:=fun x => p x w) (((input dc).comp dc h).stageAt dc (lo w) (sample w)).neg
  have t (x y n) : bit (form p x) (Cyl y n) = 1 ↔ ¬stage (g x) 0 n y := by
    rw [form_bit d]; unfold p; rw [length_cyl]
    have e := agreeCyl (sample_mem (Cyl y n))
    exact ⟨fun z o => z (stageL _ _ _ _ _ e o),(stageL _ _ _).neg _ _ e⟩
  refine ⟨form p,m,fun x y i j l u => (t _ _ _).mpr
    (fun a => (t _ _ _).mp u (stage_mono l _ a)),fun x a => ?_⟩
  obtain ⟨⟨k,c,l,u⟩,e⟩ := v x a
  refine ⟨⟨k,c,l,cap_mono ?_ u⟩,fun y s => e y ?_⟩
  · intro y w
    obtain ⟨n,r⟩ := (outside _ _).mp w
    exact stage_open (n:=n) y (not_not.mp fun z => nz (((t x y n).mpr z).symm.trans r))
  intro w
  obtain ⟨n,j⟩ := (covered _ _ _).mp w
  exact (t _ _ _).mp (s n) j

theorem TapeMap.tailMap (u : TapeMap B x) (m : N M) :
    TapeMap B (fun z => tail (x z) m) :=
  ⟨fun r => tailD (u.defn r) (Num.const _),
   fun i => (u.coord (plus m i)).congr fun _ => by rw [tail_bit]⟩

theorem TapeMap.branch (dc : DC M) (t : TapeMap B x) (u : TapeMap B y) (n : N M) :
    Visible B (fun z => bit (x z) (Cyl (y z) n) = 1) := by
  let R := fun w z => w = Cyl (y z) n ∧ bit (x z) w = 1
  have d : FamilyD R := fun i a =>
    (i.eq (cylD (u.defn a) (Num.const _))).and ((bitD (t.defn a) i).eq (Num.const _))
  have b (w) : Visible B (R w) := by
    apply Visible.both _ (t.coord w)
    apply u.local_test dc (R:=fun r => w = Cyl r n) (n:=n)
    · exact fun s => (Num.const _).eq (cylD s (Num.const _))
    exact fun _ _ h j => j.trans (cyl_eq h)
  exact (someN dc d b).congr fun _ => ⟨fun s => ⟨_,rfl,s⟩,fun ⟨_,q,s⟩ => q ▸ s⟩

theorem TapeMap.good (dc : DC M) (t : TapeMap B x) (u : TapeMap B y) (m : N M) :
    Visible B (fun z => Good (x z) (y z) m) :=
  everyN dc (R:=fun n z => bit (x z) (Cyl (tail (y z) m) n) = 1)
    (fun n a => (bitD (t.defn a) (cylD (tailD (u.defn a) (Num.const _)) n)).eq (Num.const _))
    (t.branch dc (u.tailMap m))

theorem TapeMap.leastTail (dc : DC M) (t : TapeMap B x) (u : TapeMap B y) :
    TapeMap B (fun z => selected (x z) (y z)) :=
  ⟨fun a => selectedD (t.defn a) (u.defn a),fun n =>
    least_read dc (R:=fun m z => Good (x z) (y z) m)
      (S₀:=fun m z => bit (tail (y z) m) n = 1)
      (fun m a => goodD (t.defn a) (u.defn a) m)
      (fun m a => (bitD (tailD (u.defn a) m) (Num.const _)).eq (Num.const _))
      (t.good dc u) (fun m => (u.tailMap m).coord n)⟩

end IU8114.Transport
