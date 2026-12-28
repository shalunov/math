import IU13BNativeBorelClosedProjection
import IU13BSkipFour
import TailFilter1796

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Wadge IU13B2.Dyadic.StemCode
open IU13B1.Skipped

variable {M : ZFCModel.{0}} {π i n k a w r a' w' r' : M.obj}

def PutRow (M : ZFCModel.{0}) (N π i a w r : M.obj) :=
  ∀ k, M.mem k r ↔ M.mem k N ∧
    ((∃ n, M.mem n w ∧ Address M π i n k) ∨
      (M.mem k a ∧ ¬∃ n, Address M π i n k))

theorem put_row_exists (M : ZFCModel.{0}) (π i a w : M.obj) :
    ∃ r, real M r ∧ PutRow M M.omega π i a w r := by
  obtain ⟨r,d⟩ := M.cut M.omega (push π (push i (push a (M.env w))))
    (fun s => (∃ n, M.mem n (s 4) ∧ Address M (s 1) (s 2) n (s 0)) ∨
      (M.mem (s 0) (s 3) ∧ ¬∃ n, Address M (s 1) (s 2) n (s 0)))
    (by unfold Address; int16410)
  exact ⟨r,(M.laws.power_spec _ _).mpr (fun _ h => ((d _).mp h).1),d⟩

private theorem address_nat (g : Grid M π) (h : Address M π i n k) :
    M.mem n M.omega ∧ M.mem k M.omega := by
  obtain ⟨P,pp,pm,_⟩ := g
  have e := pair_domain pm (address_iff.mp h)
  obtain ⟨j,s,_,sw,z⟩ := (pp _).mp e.1
  exact ⟨(ordered_inj (M := M) z).2.symm ▸ sw,e.2⟩

/-- Actual finite bound for all fourth-row readings used below an
original internal prefix length, even when that length is nonstandard. -/
theorem row_input_bound (g : Grid M π) (nn : M.mem n M.omega) :
    ∃ m, M.mem m M.omega ∧ ∀ k j, M.mem k n → Address M π i j k → M.mem j m := by
  obtain ⟨S,h⟩ := M.cut n (push π (M.env i))
    (fun s => ∃ j, Address M (s 1) (s 2) j (s 0)) (by unfold Address; sets16410)
  change ∀ k, M.mem k S ↔ M.mem k n ∧ ∃ j, Address M π i j k at h
  have sn : M.sub S n := fun _ k => ((h _).mp k).1
  have fin := finite_of_le (sub_bound sn) nn
  obtain ⟨U,u⟩ := M.relate S M.omega (push π (M.env i))
    (fun s => Address M (s 2) (s 3) (s 1) (s 0)) (by unfold Address; sets16410)
  change M.Rel S M.omega U (fun k j => Address M π i j k) at u
  obtain ⟨m,read⟩ := u.map (fun k ks => by
    obtain ⟨_,j,e⟩ := (h _).mp ks
    exact ⟨j,(address_nat g e).1,e,fun _ _ ee => (g.unique ee e).2⟩)
  obtain ⟨b,bw,large⟩ := IU1796.History.omega_bound fin (fun _ x => x) m
  refine ⟨b,bw,?_⟩
  intro k j kn jk
  have ks := (h _).mpr ⟨kn,j,jk⟩
  exact (g.unique (read _ ks) jk).2 ▸ large _ ks

theorem put_row_prefix (_g : Grid M π) (nn : M.mem n M.omega)
    (p : PutRow M M.omega π i a w r) (p' : PutRow M M.omega π i a' w' r')
    (sameA : same M n a a')
    (finiteRead : ∀ k j, M.mem k n → Address M π i j k → (M.mem j w ↔ M.mem j w')) :
    same M n r r' := by
  intro k kn
  have kw := M.omega_ord.1 _ nn _ kn
  rw [p,p',and_iff_right kw,and_iff_right kw]
  exact or_congr (exists_congr fun j => and_congr_left (finiteRead _ _ kn))
    (and_congr_left fun _ => sameA _ kn)

theorem put_row_written (g : Grid M π) (iw : M.mem i M.omega)
    (p : PutRow M M.omega π i a w r) :
    IU13B1.Skipped.Row M π r i w := by
  intro n nw
  obtain ⟨k,kw,e⟩ := g.total iw nw
  rw [read_grid g e,p,and_iff_right kw]
  constructor
  · exact fun h => .inl ⟨_,h,e⟩
  rintro (⟨j,jw,jk⟩|⟨_,no⟩)
  · rwa [(g.unique e jk).2]
  · exact (no ⟨_,e⟩).elim

theorem put_row_retains (g : Grid M π) (p : PutRow M M.omega π i a w r)
    {j s : M.obj} (ne : j ≠ i) (prev : IU13B1.Skipped.Row M π a j s) :
    IU13B1.Skipped.Row M π r j s := by
  intro n nw
  rw [prev _ nw]
  constructor
  · rintro ⟨k,ka,e⟩
    exact ⟨_,(p _).mpr ⟨(address_nat g e).2,.inr ⟨ka,fun ⟨_,b⟩ =>
      ne (g.unique e b).1⟩⟩,e⟩
  · rintro ⟨k,kr,e⟩
    rcases ((p _).mp kr).2 with ⟨_,_,b⟩|⟨ka,_⟩
    · exact (ne (g.unique e b).1).elim
    · exact ⟨_,ka,e⟩

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
