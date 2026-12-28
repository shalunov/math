import IU13BNativeMSFiniteRoster
import IU13BNativeConstrainedWordInclusion

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Large
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

/-- One actual internal bound covers all raw positions and all written
row positions inspected in the fixed cut of original numerical words. -/
def NumberedRosterWindow (M : ZFCModel.{0}) (F d π i j k : M.obj) :=
  ∀ s n c, M.mem s F → M.mem n M.omega → M.Map s n M.omega →
    M.mem c j → M.atPair d s c →
    M.sub n k ∧ (∀ x y, M.mem x n → Address M π i y x → M.mem y k)

private theorem word_map_domain {s a b : M.obj}
    (l : M.Map s a M.omega) (r : M.Map s b M.omega) : a = b :=
  M.laws.ext _ _ (fun i => ⟨fun h => (pair_domain r (l.2 i h).2).1,
    fun h => (pair_domain l (r.2 i h).2).1⟩)

theorem numbered_word_window_exists {F d π i j : M.obj}
    (w : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (grid : Grid M π) (jw : M.mem j M.omega) :
    ∃ k, M.mem k M.omega ∧ NumberedRosterWindow M F d π i j k := by
  obtain ⟨C,ch⟩ := M.cut F (push d (M.env j))
    (fun s => ∃ c, M.mem c (s 2) ∧ M.atPair (s 1) (s 0) c) (by sets16410)
  change NumberCut M F d j C at ch
  have cf := finite_of_le (number_cut_small dm di ch) jw
  obtain ⟨L,lh⟩ := M.relate C M.omega (M.env M.omega)
    (fun s => M.Map (s 0) (s 1) (s 2)) (by sets16410)
  change M.Rel C M.omega L (fun x n => M.Map x n M.omega) at lh
  obtain ⟨lm,lr⟩ := lh.map (by
    intro s sc
    obtain ⟨n,nw,h⟩ := (w _).mp ((ch _).mp sc).1
    exact ⟨n,nw,h,fun _ _ g => word_map_domain g h⟩)
  obtain ⟨k,kw,cap⟩ := IU1796.History.omega_bound cf (fun _ h => h) lm
  obtain ⟨b,bw,row⟩ := row_input_bound (i := i) grid kw
  obtain ⟨t,tw,l,r⟩ := two_lengths kw bw
  refine ⟨t,tw,?_⟩
  intro s n c sf nw sm cj ds
  have sc := (ch _).mpr ⟨sf,c,cj,ds⟩
  have eq : n = M.app L s := word_map_domain sm (lr _ sc)
  have nk : M.mem n k := eq.symm ▸ cap _ sc
  have sub := (ord_mem M.omega_ord kw).1 _ nk
  exact ⟨fun _ q => l _ (sub _ q),fun x y xn e => r _ (row x y (sub _ xn) e)⟩

private theorem numbered_window_definable (M : ZFCModel.{0}) (F d π i j k o : Nat) :
    M.D (fun s => ∀ x n c, M.mem x (s F) → M.mem n (s o) → M.Map x n (s o) →
      M.mem c (s j) → M.atPair (s d) x c → M.sub n (s k) ∧
      (∀ a b, M.mem a n → Address M (s π) (s i) b a → M.mem b (s k))) := by
  unfold Address
  sets16410

/-- Use an actual single map of all finite moduli, chosen canonically
by original model Foundation at each original internal numeral. -/
theorem actual_numbered_roster_window_map {F d π i : M.obj}
    (w : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (grid : Grid M π) :
    ∃ H, M.Map H M.omega M.omega ∧ ∀ j, M.mem j M.omega →
      NumberedRosterWindow M F d π i j (M.app H j) ∧
      ∀ k, M.mem k (M.app H j) → ¬NumberedRosterWindow M F d π i j k := by
  let P := fun s : Nat → M.obj => ∀ x n c, M.mem x (s 2) → M.mem n (s 6) →
    M.Map x n (s 6) → M.mem c (s 0) → M.atPair (s 3) x c →
    M.sub n (s 1) ∧ (∀ a b, M.mem a n → Address M (s 4) (s 5) b a → M.mem b (s 1))
  obtain ⟨A,r⟩ := M.relate M.omega M.omega
    (push F (push d (push π (push i (M.env M.omega))))) P
    (numbered_window_definable M 5 6 7 8 0 1 9)
  change M.Rel M.omega M.omega A (NumberedRosterWindow M F d π i) at r
  obtain ⟨H,h⟩ := M.relate M.omega M.omega (push A (M.env M.omega))
    (fun s => M.atPair (s 2) (s 0) (s 1) ∧
      ∀ k, M.mem k (s 1) → ¬M.atPair (s 2) (s 0) k) (by sets16410)
  change M.Rel M.omega M.omega H
    (fun j k => M.atPair A j k ∧ ∀ b, M.mem b k → ¬M.atPair A j b) at h
  obtain ⟨hm,hr⟩ := h.map (by
    intro j jw
    obtain ⟨B,b⟩ := M.cut M.omega (push A (M.env j))
      (fun s => M.atPair (s 1) (s 2) (s 0)) (by sets16410)
    change ∀ k, M.mem k B ↔ M.mem k M.omega ∧ M.atPair A j k at b
    obtain ⟨k,kw,win⟩ := numbered_word_window_exists (i := i) w dm di grid jw
    obtain ⟨t,hw,min⟩ := M.laws.foundation B (nonempty_set ((b k).mpr ⟨kw,(r.2 _ _ jw kw).mpr win⟩))
    have tw := ((b t).mp hw).1
    refine ⟨t,tw,⟨((b t).mp hw).2,fun y yt ya =>
      min _ yt ((b y).mpr ⟨M.omega_ord.1 _ tw _ yt,ya⟩)⟩,?_⟩
    rintro c cw ⟨hc,least⟩
    rcases M.omega_ord.2.2 _ _ cw tw with e|e|e
    · exact e
    · exact (min _ e ((b c).mpr ⟨cw,hc⟩)).elim
    · exact (least _ e ((b t).mp hw).2).elim)
  refine ⟨H,hm,?_⟩
  intro j jw
  have tw := (hm.2 _ jw).1
  exact ⟨(r.2 _ _ jw tw).mp (hr _ jw).1,
    fun k kh v => (hr _ jw).2 _ kh ((r.2 _ _ jw (M.omega_ord.1 _ tw _ kh)).mpr v)⟩

end IU13B1.NativeProjection

