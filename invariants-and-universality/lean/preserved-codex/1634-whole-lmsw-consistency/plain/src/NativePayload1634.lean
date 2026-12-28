import NativeMaskBits1634

/-! Codes for the actual payload on every occupied row of both tiers. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

open IU16410.Construct (collect collect_df collect_iff)
def payload (V : ZFCModel.{0}) (B r i : V.obj) :=
  IU16410.Construct.collect V (fun x => V.mem x B ∧ V.atPair r i x)

theorem payload_iff (V : ZFCModel.{0}) (B r i x : V.obj) :
    V.mem x (payload V B r i) ↔ V.mem x B ∧ V.atPair r i x :=
  IU16410.Construct.collect_iff (V.defineSet B (fun x => V.atPair r i x) (by slots1634)) x

theorem payloadDF {Z : Type} {C : V.Ctx Z} {r i : Z → V.obj}
    (B : V.obj) (f : DF C r) (g : DF C i) : DF C (fun z => payload V B (r z) (i z)) :=
  IU16410.Construct.collect_df (fun z x => V.mem x B ∧ V.atPair (r z) (i z) x)
    ((DP.mem (DF.here _) (DF.const _ B)).both (DP.atPair f.up g.up (DF.here _)))
    (fun _ => ⟨_,payload_iff _ _ _ _⟩)

def Match (V : ZFCModel.{0}) (B p q : V.obj) :=
  ∀ i, V.mem i (π₀ V p) → V.mem i (π₀ V q) → ∀ y, V.mem y B →
    (V.atPair (π₁ V p) i y ↔ V.atPair (π₁ V q) i y)

theorem row_mask (v : Scale V) (ik : V.InfiniteCard k) (n : V.Next k K)
    (le : V.AtMost k V.omegaOne) :
    ∃ a : Mask V V.omegaOne (rows V v.c V.omegaTwo K).valid,
    ∀ p q, (rows V v.c V.omegaTwo K).valid p → (rows V v.c V.omegaTwo K).valid q →
      a.Fits p q → Match V V.omegaTwo p q := by
  obtain ⟨S,t,l⟩ := small_universe (inf_one V) (inf_two V) v.second (V.refl_bound _)
  obtain ⟨F,m,j⟩ := IU16410.ZFCModel.trans l (sym_bound v.second)
  let valid := (rows V v.c V.omegaTwo K).valid
  have good (p i) (hp : valid p) : V.mem (payload V V.omegaTwo (π₁ V p) i) S := by
    have size := IU16410.ZFCModel.trans (row_data ik n hp).size le
    exact (t _).mpr ⟨fun _ h => ((payload_iff _ _ _ _ _).mp h).1,
      fibre_size (i:=i) size fun _ h => ((payload_iff _ _ _ _ _).mp h).2⟩
  let Fp := fun p i => V.ev F (payload V V.omegaTwo (π₁ V p) i)
  obtain ⟨a,u⟩ := bit_mask (inf_one V) valid v.c (fun p i => V.mem i (π₀ V p))
    (fun f g => DP.mem g (fieldDF V false f))
    (fun _ h => ⟨_,IU16410.ZFCModel.trans (row_data ik n h).dom le,fun _ b => b⟩)
    (fun p i z => V.mem z (Fp p i))
    (fun d e f => DP.mem f ((DF.const _ F).ev (payloadDF _ (fieldDF V true d) e)))
  refine ⟨a,?_⟩
  intro p q hp hq ok i a b y hy
  have e : Fp p i = Fp q i := by
    apply V.laws.ext
    intro z
    by_cases h : V.mem z V.omegaOne
    · exact u _ _ ok _ ((row_data ik n hp).sub _ a) a b z h
    exact iff_of_false (fun g => h ((V.laws.power_spec _ _).mp (ev_mem m (good p i hp)) _ g))
      (fun g => h ((V.laws.power_spec _ _).mp (ev_mem m (good q i hq)) _ g))
  have eq := ev_inj m j (good p i hp) (good q i hq) e
  have w := (congrArg (V.mem y) eq).to_iff
  rwa [payload_iff,payload_iff,and_iff_right hy,and_iff_right hy] at w

theorem match_join {d r e s : V.obj} (b : Data V T B k e s)
    (h : ∀ i, V.mem i d → V.mem i e → ∀ y, V.mem y B →
      (V.atPair r i y ↔ V.atPair s i y)) :
    preserve V B (join V d e) (join V r s) d r := by
  have sub : V.sub r (join V r s) := fun _ t => (join_iff _ _ _ _).mpr (.inl t)
  refine ⟨fun _ t => (join_iff _ _ _ _).mpr (.inl t),sub,?_⟩
  intro i j hi hj _ y hy
  have get {i} (u : V.mem i d) (t : V.atPair (join V r s) i y) : V.atPair r i y := by
    rcases (join_iff _ _ _ _).mp t with f|f
    · exact f
    · exact (h i u (b.keys f).1 y hy).mpr f
  exact ⟨fun t => ⟨get hi t.1,get hj t.2⟩,fun t => ⟨sub _ t.1,sub _ t.2⟩⟩

theorem merge_match (ik : V.InfiniteCard k) (n : V.Next k K)
    (a : (rows V T B K).valid p) (b : (rows V T B K).valid q) (h : Match V B p q) :
    let z := V.ordered (join V (π₀ V p) (π₀ V q)) (join V (π₁ V p) (π₁ V q))
    Refines (rows V T B K) z p ∧ Refines (rows V T B K) z q := by
  have i := row_data ik n a
  have j := row_data ik n b
  have u := valid_row ik n (i.join ik j)
  refine ⟨⟨u,a,_,_,_,_,rfl,row_eq a,match_join j h⟩,u,b,_,_,_,_,rfl,row_eq b,?_⟩
  have comm (x y) : join V x y = join V y x := by
    apply V.laws.ext
    intro z
    rw [join_iff,join_iff,or_comm]
  rw [comm (π₀ V p),comm (π₁ V p)]
  exact match_join i (fun _ e f _ g => (h _ f e _ g).symm)

end Lock
end
end IU1634.Native
