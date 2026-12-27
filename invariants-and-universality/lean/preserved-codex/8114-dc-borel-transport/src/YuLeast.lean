import YuPull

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

variable {R S₀ : N M → M.obj → Prop}

theorem least_index (dc : DC M) (p : FamilyD R) (h : ∀ i, Visible B (R i)) (i : N M) :
    Visible B (fun z => i = minim (fun n => R n z)) := by
  let L := fun i z => Machine.Smallest (fun n => R n z) i
  have d : FamilyD L := by
    intro Γ A _ _ n a
    apply D.and (p n a)
    apply D.allN
    let v := Num.norm (V.last A)
    exact (v.lt n.up).imp (p v a.up).neg
  have u (k) : Visible B (L k) :=
    (h k).both (everyN dc (R:=fun j z => j < k → ¬ R j z)
      (fun j a => (j.lt (Num.const _)).imp (p j a).neg)
      (fun j => (fixed dc B _).imp (h j).neg))
  apply ((u i).either ((fixed dc B (i = 0)).both (someN dc d u).neg)).congr
  intro z
  rw [minim,pick_iff]
  constructor
  · rintro (⟨a,_⟩|⟨a,b⟩)
    · exact .inl a
    exact .inr ⟨a,fun ⟨j,q⟩ => b ⟨j,q,fun _ g => Machine.Smallest.eq g q⟩⟩
  rintro (a|⟨a,b⟩)
  · exact .inl ⟨a,fun _ g => Machine.Smallest.eq g a⟩
  exact .inr ⟨a,fun ⟨j,q,_⟩ => b ⟨j,q⟩⟩

theorem least_read (dc : DC M) (p : FamilyD R) (q : FamilyD S₀)
    (h : ∀ i, Visible B (R i)) (g : ∀ i, Visible B (S₀ i)) :
    Visible B (fun z => S₀ (minim (fun n => R n z)) z) := by
  let U := fun i z => i = minim (fun n => R n z) ∧ S₀ i z
  have d : FamilyD U := by
    intro Γ A _ a i w
    apply D.and _ (q i w)
    exact i.eq (minD (P:=fun z n => R n (a z)) (p (Num.norm (V.last _)) w.up))
  apply (someN dc d (fun i => (least_index dc p h i).both (g i))).congr
  intro z
  exact ⟨fun t => ⟨_,rfl,t⟩,fun ⟨_,e,t⟩ => e ▸ t⟩

open Program
theorem TapeMap.passes (dc : DC M) (u : TapeMap B x) (v : TapeMap B y) (p : N M) :
    Visible B (fun z => Passes (x z) (y z) p) :=
  let b := v.readout dc p
  (v.table dc b p).both ((v.degree dc b).both (u.relative dc b))

theorem TapeMap.firstMap (dc : DC M) (u : TapeMap B x) (v : TapeMap B y) :
    TapeMap B (fun z => first (x z) (y z)) := by
  refine ⟨fun a => Program.firstD (u.defn a) (v.defn a),fun n => ?_⟩
  exact least_read dc (R:=fun i z => Passes (x z) (y z) i)
    (S₀:=fun i z => bit (Program.readout (y z) i) n = 1)
    (fun i a => passesD (u.defn a) (v.defn a) i)
    (fun i a => (bitD (readoutD (v.defn a) i) (Num.const _)).eq (Num.const _))
    (u.passes dc v) (fun i => (v.readout dc i).coord n)

theorem TapeMap.realMap (u : TapeMap (cant M) x) :
    RealMap (fun r => x r.v) := by
  obtain ⟨G,w⟩ := replace (M.power M.omega)
    ((V.root M).ord (u.defn (V.root M)).v)
  refine ⟨⟨G,fun z => (w z).trans ⟨?_,?_⟩⟩,u.coord⟩
  · rintro ⟨b,m,rfl⟩
    exact ⟨⟨b,(M.power_spec _ _).mp m⟩,rfl⟩
  rintro ⟨r,rfl⟩
  exact ⟨r.v,(M.power_spec _ _).mpr r.sub,rfl⟩

theorem candidate_map (dc : DC M) {f : Real M → Real M} (h : RealMap f) (c : Real M) :
    RealMap (candidate f c) := by
  have u := input dc
  have a := (u.joinMap (constant dc _ c)).jumpMap dc
  have m := (u.firstMap dc (a.comp dc h)).realMap
  have e : (fun r : Real M => first (view M r.v) (f (jump (join (view M r.v) c)))) =
      candidate f c := funext fun r => by rw [view_eq]; rfl
  rw [← e]; exact m

theorem first_program_graph (dc : DC M) {f : Real M → Real M} (h : RealMap f) (c : Real M) :
    HasEvaluation (sq M) (fun p => candidate f c p.1 = p.2) :=
  (candidate_map dc h c).graph dc

end IU8114.Transport
