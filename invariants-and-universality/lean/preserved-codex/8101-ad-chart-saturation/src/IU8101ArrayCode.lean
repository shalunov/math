import IU8101MetricSquare

/-! One real for an internal partial product. The unused coordinates
are forced to zero, and every bit is fixed by its two projections. -/
open IU16410 IU823FO IU8111
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

def slice (M : Model.{u}) (r : M.obj) (i : N M) :=
  Chart.part M M.omega (fun k => M.mem (cp i (asN M k)).v r)

theorem sliceV {r : Γ → M.obj} {i : Γ → N M} (v : V A r) (n : Num A i) :
    V A (fun a => slice M (r a) (i a)) := by
  unfold slice Chart.part
  apply V.pick (V.const _)
  fd

theorem slice_mem (M : Model.{u}) (r : M.obj) (i : N M) (k : M.obj) :
    M.mem k (slice M r i) ↔ M.mem k M.omega ∧ M.mem (cp i (asN M k)).v r := by
  apply Chart.part_spec
  fd

theorem slice_bit (M : Model.{u}) (r : M.obj) (i k : N M) :
    M.mem k.v (slice M r i) ↔ M.mem (cp i k).v r := by
  rw [slice_mem,asN_v,and_iff_right k.ok]

theorem slice_sub (M : Model.{u}) (r : M.obj) (i : N M) :
    M.sub (slice M r i) M.omega := fun _ h => ((slice_mem _ _ _ _).mp h).1

theorem Stream.slice_stream {C : Chart M} {f : M.obj → M.obj} (s : Stream C f) (i : N M) :
    Stream C (fun z => slice M (f z) i) :=
  ⟨fun v => sliceV (s.defn v) (Num.const _),fun _ => slice_sub _ _ _,
    fun k => (s.bits (cp i k)).congr fun _ => (slice_bit _ _ _ _).symm⟩

def PackedBits (M : Model.{u}) (Dm C I x : M.obj) (k : N M) :=
  M.mem (lo k).v I ∧ M.mem (hi k).v
    (code M (read M Dm (lo k).v) (read M C (lo k).v) (read M x (lo k).v))

def pack (M : Model.{u}) (Dm C I x : M.obj) :=
  Chart.part M M.omega (fun k => PackedBits M Dm C I x (asN M k))

theorem packV {Dm C I x : Γ → M.obj} (d : V A Dm) (c : V A C) (a : V A I) (v : V A x) :
    V A (fun z => pack M (Dm z) (C z) (I z) (x z)) := by
  unfold pack Chart.part PackedBits
  apply V.pick (V.const _)
  repeat' first | with_reducible apply codeV | fo2

theorem pack_mem (M : Model.{u}) (Dm C I x z : M.obj) :
    M.mem z (pack M Dm C I x) ↔ M.mem z M.omega ∧ PackedBits M Dm C I x (asN M z) := by
  apply Chart.part_spec
  unfold PackedBits
  repeat' first | with_reducible apply codeV | fo2

def packed (M : Model.{u}) (Dm C I x : M.obj) : Real M :=
  ⟨pack M Dm C I x,fun _ h => ((pack_mem _ _ _ _ _ _).mp h).1⟩

theorem pack_bit (M : Model.{u}) (Dm C I x : M.obj) (k : N M) :
    M.mem k.v (pack M Dm C I x) ↔ PackedBits M Dm C I x k := by
  rw [pack_mem,asN_v,and_iff_right k.ok]

theorem slice_pack (Dm C I x : M.obj) (i : N M) (hi : M.mem i.v I) :
    slice M (pack M Dm C I x) i =
      code M (read M Dm i.v) (read M C i.v) (read M x i.v) := by
  apply M.ext
  intro k
  rw [slice_mem,pack_bit,PackedBits,lo_cp,hi_cp,and_iff_right hi]
  constructor
  · rintro ⟨h,t⟩
    rw [show asN M k = ⟨k,h⟩ from asN_v ⟨_,h⟩] at t
    exact t
  · intro t
    have h := code_real _ _ _ _ k t
    exact ⟨h,by rw [show asN M k = ⟨k,h⟩ from asN_v ⟨_,h⟩]; exact t⟩

def Padded (M : Model.{u}) (I r : M.obj) :=
  ∀ k : N M, M.mem k.v r ↔ M.mem (lo k).v I ∧ M.mem (cp (lo k) (hi k)).v r

theorem pack_padded (M : Model.{u}) (Dm C I x : M.obj) :
    Padded M I (pack M Dm C I x) := by
  intro k
  rw [pack_bit,pack_bit,PackedBits,PackedBits,lo_cp,hi_cp,and_self_left]

theorem padded_test {B : Chart M} {f : M.obj → M.obj} (s : Stream B f) (I : M.obj) :
    Test B (fun z => Padded M I (f z)) := by
  unfold Padded
  apply test_all
  · intro Δ W i z n v
    exact (n.v.mem (s.defn v)).iff ((n.lo.v.mem (V.const I)).and
      ((n.lo.cp n.hi).v.mem (s.defn v)))
  exact fun i => (s.bits i).iff ((test_const B _).and (s.bits _))

def unpack (M : Model.{u}) (X Dm C I r : M.obj) :=
  tab M I fun i => point M (read M X i) (read M Dm i) (read M C i) (slice M r (asN M i))

theorem unpackV (X Dm C I : M.obj) {r : Γ → M.obj} (v : V A r) :
    V A (fun z => unpack M X Dm C I (r z)) := by
  unfold unpack tab
  apply V.pick (V.const _)
  repeat' first | with_reducible apply pointV | with_reducible apply sliceV | fo2

theorem unpack_spec (M : Model.{u}) (X Dm C I r : M.obj) :
    On M I (unpack M X Dm C I r) ∧ ∀ i : N M, M.mem i.v I →
      read M (unpack M X Dm C I r) i.v =
        point M (read M X i.v) (read M Dm i.v) (read M C i.v) (slice M r i) := by
  have a := tab_spec I (pointV ((V.const X).rd (V.root M)) ((V.const Dm).rd (V.root M))
    ((V.const C).rd (V.root M)) (sliceV (V.const r) (Num.norm (V.root M))))
  refine ⟨a.1,fun i hi => ?_⟩
  unfold unpack
  rw [a.2 _ hi,asN_v]

def Codes (M : Model.{u}) (X Dm C R : M.obj) :=
  On M M.omega X ∧ On M M.omega Dm ∧ On M M.omega C ∧ On M M.omega R ∧
    ∀ i, M.mem i M.omega →
      Polish M (read M X i) (read M Dm i) (read M C i) (read M R i)

variable {X Dm C R I x r : M.obj}

theorem Codes.atCoord (p : Codes M X Dm C R) (i : N M) :
    Polish M (read M X i.v) (read M Dm i.v) (read M C i.v) (read M R i.v) :=
  p.2.2.2.2 _ i.ok

theorem Codes.presented (p : Codes M X Dm C R) :
    Presented M X Dm C := ⟨p.2.1,p.2.2.1,fun i h => (p.2.2.2.2 i h).dense⟩

theorem unpack_pack (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (h : M.mem x (Part M X I)) :
    unpack M X Dm C I (pack M Dm C I x) = x := by
  have u := unpack_spec M X Dm C I (pack M Dm C I x)
  have b := (mem_part _ _ _ _).mp h
  apply On.ext u.1 b.1
  intro j hj
  let i : N M := ⟨j,a j hj⟩
  exact (u.2 i hj).trans ((congrArg (point M (read M X j) (read M Dm j) (read M C j))
    (slice_pack Dm C I x i hj)).trans (point_code (p.atCoord i) (b.2 j hj)))

def ArrayTest (M : Model.{u}) (Dm C R I r : M.obj) :=
  Padded M I r ∧ ∀ i : N M, M.mem i.v I →
    RangeTest M (read M Dm i.v) (read M C i.v) (read M R i.v) (slice M r i)

theorem array_spec (p : Codes M X Dm C R) (a : M.sub I M.omega) (sr : M.sub r M.omega)
    (b : ArrayTest M Dm C R I r) :
    M.mem (unpack M X Dm C I r) (Part M X I) ∧ pack M Dm C I (unpack M X Dm C I r) = r := by
  have u := unpack_spec M X Dm C I r
  have e (i : N M) (h : M.mem i.v I) := point_spec (p.atCoord i) (slice_sub M r i) (b.2 i h)
  refine ⟨(mem_part _ _ _ _).mpr ⟨u.1,fun j hj => ?_⟩,?_⟩
  · let i : N M := ⟨j,a j hj⟩
    exact (u.2 i hj).symm ▸ (e i hj).1
  · apply M.ext
    intro z
    by_cases h : M.mem z M.omega
    · let k : N M := ⟨z,h⟩
      rw [pack_bit M _ _ _ _ k,b.1 k,PackedBits]
      apply and_congr_right
      intro hi
      rw [u.2 _ hi,← (e _ hi).2,slice_bit]
    · exact iff_of_false (fun hz => h (((pack_mem _ _ _ _ _ _).mp hz).1))
        (fun hz => h (sr z hz))

end IU8101.FO
