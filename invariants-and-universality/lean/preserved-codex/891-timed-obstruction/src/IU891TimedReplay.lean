import IU891TimedPrefix
import IU892DPairAppend
import IU892MTower

/-! A single internal set of accepted histories. At a category step
    its missing children form an actual §8.9.2 meager set. At a random
    step the exceptional set is measured here by the native tape budget. -/
open IU823FO IU881 Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_inj encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get HasBoth Graph Sub MeagerIn Nowhere Thin)
open IU821FO (OpenAt AllOpen Dense Agree InCyl Cyl)
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {a b c d f g s t r x y : M.obj} {n : N M} {u v w : Real M}

open IU891.Ordered
open IU.SmallTests (Probability Prefix Child)
variable {Γ : Type u} {A : Ctx M Γ} {L Q : Γ → M.obj} {j : Γ → N M} {R : Γ → Real M}
variable {W T : Word M} {G H F μ B : M.obj} {i k : N M}

open IU.SmallTests (Miss)
def passed (W : Word M) (n : N M) (B : M.obj) :=
  cut M (M.power (cross M M.omega (bits M))) fun x =>
    ∃ i : N M, Maps M i.v (bits M) x ∧ Holds W.w n B i (replay W i x)

theorem passed_spec (W : Word M) (n : N M) (B : M.obj) (hx : MapTo x i.v (bits M)) :
    M.mem x (passed W n B) ↔ Holds W.w n B i (replay W i x) := by
  have d : D (base M) (fun x => ∃ i : N M, Maps M i.v (bits M) x ∧
      Holds W.w n B i (replay W i x)) := by
    apply D.exN
    apply D.and
    · unfold Maps; fo
    have j := Num.norm (V.last (base M))
    exact holdsD _ (Num.const _) (V.const _) j (replayV _ j (V.root M).up)
  rw [passed,mem_cut _ d]
  constructor
  · rintro ⟨_,k,g,e⟩
    obtain rfl := N.ext (M:=M) (IU.SmallTests.Graph.dom_eq (zf M) (map_iff.mpr g).1 hx.1)
    exact e
  · intro e
    refine ⟨(M.power_spec _ _).mpr ?_,i,map_iff.mp hx,e⟩
    intro p hp
    obtain ⟨k,l,hk,o⟩ := hx.1.1 _ hp
    exact (cross_product _ _ _).mpr ⟨k,l,(omega M).closed (zf M) i.ok k hk,
      hx.range ⟨p,o,hp⟩,o⟩

theorem passed_root (h : M.mem B (wordLaw W.w n)) : M.mem M.empty (passed W n B) := by
  have e : MapTo M.empty (0 : N M).v (bits M) :=
    IU.SmallTests.EmptySet.map (show IU.SmallTests.EmptySet M.empty from M.empty_spec) _
  rw [passed_spec W n B (i:=0) e,replay_empty]
  exact ((mem_suffix _ _ _ _ _).mp h).2

theorem passed_end (W : Word M) (B : M.obj) (hx : MapTo x n.v (bits M)) :
    M.mem x (passed W n B) ↔ M.mem (replay W n x) B :=
  (passed_spec W n B hx).trans (finish W.w _ _ _)

theorem child_exists (hx : MapTo x i.v (bits M)) (v : Real M) :
    ∃ y, Child y x i.v (encode v) (bits M) := by
  obtain ⟨y,h⟩ := IU.SmallTests.Pairing.extend (zf M) x i.v (encode v)
  have s : IU.SmallTests.Succ (S i).v i.v := ReverseZF.succ_spec M _
  exact ⟨y,_,s,IU.SmallTests.Pairing.extend_map (zf M) hx (bit_mem v) s h,
    fun p hp => (h p).mpr (.inl hp),get_iff.mpr ((h _).mpr (.inr (ordered _ _)))⟩

theorem missed_child (hi : i < W.n) (hx : MapTo x i.v (bits M))
    (m : Miss a (passed W n B) x i.v (bits M)) (v : Real M) :
    ¬ M.mem (encode v) a ↔
      Holds W.w n B (S i) (snoc i (replay W i x) (inputAt W i v)) := by
  have child (y : M.obj) (h : Child y x i.v (encode v) (bits M)) :
      M.mem y (passed W n B) ↔
        Holds W.w n B (S i) (snoc i (replay W i x) (inputAt W i v)) := by
    have e := replay_child hi hx h
    obtain ⟨l,s,g,_⟩ := h
    rw [succ_eq M s] at g
    rw [passed_spec W n B (i:=S i) g,e,decode_encode]
  constructor
  · intro away
    by_contra h
    apply away
    refine (m _).mpr ⟨bit_mem v,?_⟩
    rintro ⟨y,hy,r⟩
    exact h ((child y hy).mp r)
  · intro h g
    obtain ⟨y,hy⟩ := child_exists hx v
    exact ((m _).mp g).2 ⟨y,hy,(child y hy).mpr h⟩

theorem random_miss (h : n ≤ W.n) (hi : i < n) (hx : MapTo x i.v (bits M))
    (tag : M.mem i.v W.tags) (m : Miss a (passed W n B) x i.v (bits M)) :
    M.mem x (passed W n B) ↔ Fair M (fun v => ¬ M.mem (encode v) a) := by
  rw [passed_spec W n B hx,replay_step h hi,ite_eq_left tag]
  exact fair_congr fun z => (missed_child (tll hi h) hx m z).symm

theorem category_step (h : n ≤ W.n) (hi : i < n) (hx : MapTo x i.v (bits M))
    (tag : ¬ M.mem i.v W.tags) (ok : M.mem x (passed W n B)) (μ : M.obj) :
    IU.SmallTests.Step (schedule W n μ) (passed W n B) x i.v (bits M) M.omega := by
  obtain ⟨a,m⟩ := (zf M).miss (passed W n B) x i.v (bits M)
  rw [passed_spec W n B hx,replay_step h hi,ite_eq_right tag] at ok
  obtain ⟨O,d,e⟩ := ok
  refine ⟨M.empty,a,schedule_read.mpr ⟨hi,(ite_eq_right tag).symm⟩,m,
    .inl ⟨M.empty_spec,avoided (fun y hy => ((m _).mp hy).1) ?_⟩⟩
  exact ⟨O,d,fun z hz => (missed_child (tll hi h) hx m z).mpr (e z hz)⟩

end IU891.Timed
