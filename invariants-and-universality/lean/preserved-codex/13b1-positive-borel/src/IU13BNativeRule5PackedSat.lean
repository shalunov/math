import IU13BNativeRule5PackedStack
import IU13BNativeRule5SignedDefs
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

def Represents (V : ZFCModel.{0}) (Low Small Ω Zero One e a : V.obj) :=
  V.Map a Ω Low ∧ ∀ i x, V.mem i Ω → V.atPair a i x → ReadValue V Low Small Zero One e i x

theorem represents_iff {Low Small e a : V.obj} :
    Represents V Low Small V.omega V.empty V.one e a ↔ Packs V Low Small e a := by
  constructor
  · exact fun r => ⟨r.1,fun _ iw => r.2 _ _ iw (r.1.2 _ iw).2⟩
  · exact fun r => ⟨r.1,fun _ _ iw ax => map_at r.1 ax ▸ r.2 _ iw⟩

/-- The genuine graph a is used in defining the table by separation.
Its reads are entirely internal to the successor level. -/
theorem packed_satisfaction {β W Small S : V.obj}
    (o : V.Ordinal β) (w : levels V β W) (tg : Tags V Small)
    (sm : V.mem Small (V.app W β)) :
    ∃ T, V.sub T (V.app W β) ∧
      ∀ p e a, V.mem p Small → V.mem e (V.app W β) → Packs V (V.app W β) Small e a →
        (ScopedTaggedRead V Small V.empty V.one T p e ↔ V.atPair S p a) := by
  let Low := V.app W β
  obtain ⟨T,t⟩ := V.cut Low
    (push Small (push V.empty (push V.one (push V.omega (push Low (V.env S))))))
    (fun r => ∃ p e a, V.mem p (r 1) ∧ V.mem e (r 5) ∧
      NativeTaggedSlot V (r 1) (r 2) (r 3) p e (r 0) ∧
      Represents V (r 5) (r 1) (r 4) (r 2) (r 3) e a ∧ V.atPair (r 6) p a)
    (by unfold Represents ReadValue ScopedTaggedRead ScopedTaggedSlot NativeTaggedSlot; sets16410)
  change ∀ y, V.mem y T ↔ V.mem y Low ∧ ∃ p e a, V.mem p Small ∧ V.mem e Low ∧
    NativeTaggedSlot V Small V.empty V.one p e y ∧
    Represents V Low Small V.omega V.empty V.one e a ∧ V.atPair S p a at t
  refine ⟨T,fun _ h => ((t _).mp h).1,?_⟩
  intro p e a ps el pk
  constructor
  · rintro ⟨y,yt,tag⟩
    obtain ⟨_,q,f,b,_,_,tag',rep,sat⟩ := (t _).mp yt
    obtain ⟨rfl,rfl⟩ := tag_injective tg.nat tg.pairs ps (native_bounded_tagged_slot_iff.mp tag) tag'
    have eq := stack_unique (w.trans o (at_top _ _)) pk (represents_iff.mp rep)
    exact eq.symm ▸ sat
  · intro sat
    obtain ⟨y,yl,tag⟩ := tag_in_rank o w tg sm ps el
    exact ⟨y,(t _).mpr ⟨yl,p,e,a,ps,el,tag,represents_iff.mpr pk,sat⟩,
      native_bounded_tagged_slot_iff.mpr tag⟩

def PackedRow (V : ZFCModel.{0}) (Small Zero One T e C B : V.obj) :=
  V.sub B C ∧ ∀ p, V.mem p C → (V.mem p B ↔ ScopedTaggedRead V Small Zero One T p e)

theorem row_code (s z o t e c b : Nat) :
    codesIn (fun V _ r => PackedRow V (r s) (r z) (r o) (r t) (r e) (r c) (r b)) :=
  changeCode (ciAnd (ciSub b c) (ciBall c (ciIff (ciMem 0 (b+1))
    (tagged_read_formula (s+1) (z+1) (o+1) (t+1) 0 (e+1))))) (fun _ _ _ => Iff.rfl)

theorem row_iff {Small T e C B S a : V.obj} (c : V.sub C Small)
    (r : ∀ p, V.mem p Small → (ScopedTaggedRead V Small V.empty V.one T p e ↔ V.atPair S p a)) :
    PackedRow V Small V.empty V.one T e C B ↔ typeTruth V C S a B := by
  constructor
  · rintro ⟨bc,h⟩ p
    exact ⟨fun pb => ⟨bc _ pb,(r _ (c _ (bc _ pb))).mp ((h _ (bc _ pb)).mp pb)⟩,
      fun ⟨pc,pa⟩ => (h _ pc).mpr ((r _ (c _ pc)).mpr pa)⟩
  · intro h
    exact ⟨fun _ pb => ((h _).mp pb).1,
      fun _ pc => ((h _).trans (and_iff_right pc)).trans (r _ (c _ pc)).symm⟩

end IU13B1.RankClock.Rule5.Scope
