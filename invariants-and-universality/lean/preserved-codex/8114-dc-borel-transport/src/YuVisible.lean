import YuReductions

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

open Finite

theorem TapeMap.local_test (dc : DC M) (u : TapeMap B x) {R : Real M → Prop}
    {n : N M} (r : Region M R) (l : Local n R) : Visible B (fun z => R (x z)) := by
  let S := fun w z => R (sample w) ∧ Agree (sample w) (x z) n
  have d : FamilyD S := fun w a =>
    (r (sampleD w)).and (agreeD (sampleD w) (u.defn a) (Num.const n))
  apply (someN dc d (fun w => (fixed dc B _).both ((constant dc B _).agree dc u n))).congr
  intro z
  constructor
  · intro h
    have e := agreeCyl (sample_mem (Cyl (x z) n))
    exact ⟨_,l _ _ e h,fun i p => (e i p).symm⟩
  exact fun ⟨_,a,b⟩ => l _ _ b a

theorem TapeMap.verified (dc : DC M) (u : TapeMap B x) (t : N M) :
    Visible B (fun z => Verified (x z) t) :=
  u.local_test dc (n:=lo t) (fun h => validD h (Num.const _)) (fun _ _ a => certificate_local a)

theorem TapeMap.out (dc : DC M) (u : TapeMap B x) (e n k : N M) :
    Visible B (fun z => Out (x z) e n k) := by
  apply someN dc (R:=fun t z => Verified (x z) t ∧ Row t e n k)
  · exact fun t a => (validD (u.defn a) t).and (rowD t (Num.const _) (Num.const _) (Num.const _))
  exact fun t => (u.verified dc t).both (fixed dc B _)

theorem TapeMap.table (dc : DC M) (u : TapeMap B x) (v : TapeMap B y) (e : N M) :
    Visible B (fun z => Implements (x z) e (bit (y z))) := by
  apply everyN dc (R:=fun n z => ∀ k, Out (x z) e n k ↔ bit (y z) n = k)
  · intro Γ A _ _ i a
    apply D.allN
    let k := Num.norm (V.last A)
    exact (Program.evalD (u.defn a.up) (Num.const _) i.up k).iff
      ((bitD (v.defn a.up) i.up).eq k)
  intro n
  apply everyN dc (R:=fun k z => Out (x z) e n k ↔ bit (y z) n = k)
  · exact fun k a => (Program.evalD (u.defn a) (Num.const _) (Num.const _) k).iff
      ((bitD (v.defn a) (Num.const _)).eq k)
  exact fun k => (u.out dc e n k).iff (v.eq_num dc n k)

theorem TapeMap.reduce (dc : DC M) (u : TapeMap B x) (v : TapeMap B y) :
    Visible B (fun z => TLe (y z) (x z)) :=
  (someN dc (R:=fun e z => Implements (x z) e (bit (y z)))
    (fun i a => Program.implementsD (u.defn a) i (v.defn a)) (u.table dc v)).congr
    fun _ => numerical_iff _ _

theorem TapeMap.degree (dc : DC M) (u : TapeMap B x) (v : TapeMap B y) :
    Visible B (fun z => degree (x z) = degree (y z)) :=
  ((v.reduce dc u).both (u.reduce dc v)).congr fun _ => degree_eq _ _

theorem TapeMap.jumpMap (dc : DC M) (u : TapeMap B x) :
    TapeMap B (fun z => jump (x z)) := by
  refine ⟨fun a => jumpD (u.defn a),fun i => ?_⟩
  have d : FamilyD (M:=M) (fun t z => HaltCert (x z) i t) :=
    fun t a => (validD (u.defn a) t.lo).and
      (rowD t.lo (Num.const _) ((Num.const _).cp t.hi) (Num.const _))
  exact (someN dc d (fun t => (u.verified dc _).both (fixed dc B _))).congr
    fun _ => jump_spec _ _

theorem TapeMap.readout (dc : DC M) (u : TapeMap B x) (e : N M) :
    TapeMap B (fun z => Program.readout (x z) e) := by
  refine ⟨fun a => Program.readoutD (u.defn a) (Num.const _),fun i => ?_⟩
  apply (u.out dc e i 1).congr
  intro z
  have g : Inside (fun i => if Out (x z) e i 1 then (1 : N M) else 0) :=
    graph_exists (Num.cond (Program.evalD (RV.const _) (Num.const _) (Num.norm (V.root M))
      (Num.const _)) (Num.const _) (Num.const _))
  rw [Program.readout,g.bit_tape]
  by_cases h : Out (x z) e i 1 <;> simp [h,Ne.symm nz]

theorem TapeMap.joinMap (u : TapeMap B x) (v : TapeMap B y) :
    TapeMap B (fun z => join (x z) (y z)) := by
  refine ⟨fun a => (u.defn a).join (v.defn a),fun i => ?_⟩
  rcases parity i with ⟨n,rfl|rfl⟩
  · exact (u.coord n).congr fun _ => Iff.of_eq (congrArg (· = 1) (join_spec _ _ n).1)
  exact (v.coord n).congr fun _ => Iff.of_eq (congrArg (· = 1) (join_spec _ _ n).2)

end IU8114.Transport
