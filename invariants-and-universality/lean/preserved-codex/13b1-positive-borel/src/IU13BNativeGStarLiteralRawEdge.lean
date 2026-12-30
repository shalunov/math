import IU13BNativeGStarAppendTable
import IU13BNativeGStarSelectedRegisters

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10500000

open IU16410 IU16410.ZFCModel
open IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}}

def RoundFields (M : ZFCModel.{0}) (p n l k t u w x s : M.obj) : Prop :=
  ∃ a b c d e f, a = M.ordered x s ∧ b = M.ordered w a ∧ c = M.ordered u b ∧
    d = M.ordered t c ∧ e = M.ordered k d ∧ f = M.ordered l e ∧ p = M.ordered n f

private theorem round_fields_code {p n l k t u w x s : M.obj} :
    RoundFields M p n l k t u w x s ↔ p = RoundCode M n l k t u w x s := by
  constructor
  · rintro ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
    exact h
  · exact fun h => ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩

def RawReplacement (M : ZFCModel.{0}) (p x q : M.obj) : Prop :=
  ∃ n l k t u w old s, RoundFields M p n l k t u w old s ∧ RoundFields M q n l k t u w x s

def withRaw (r : GStarRound M) (x : M.obj) : GStarRound M := {r with x := x}

theorem replacement_exact (r : GStarRound M) (x q : M.obj) :
    RawReplacement M (packet r) x q ↔ q = packet (withRaw r x) := by
  constructor
  · rintro ⟨n,l,k,t,u,w,old,s,base,out⟩
    have e := round_fields_code.mp base
    change RoundCode M r.n r.l r.k r.t r.u r.w r.x r.s = _ at e
    unfold RoundCode at e
    obtain ⟨hn,e₁⟩ := ordered_inj (M := M) e
    obtain ⟨hl,e₂⟩ := ordered_inj (M := M) e₁
    obtain ⟨hk,e₃⟩ := ordered_inj (M := M) e₂
    obtain ⟨ht,e₄⟩ := ordered_inj (M := M) e₃
    obtain ⟨hu,e₅⟩ := ordered_inj (M := M) e₄
    obtain ⟨hw,e₆⟩ := ordered_inj (M := M) e₅
    obtain ⟨hx,hs⟩ := ordered_inj (M := M) e₆
    subst n l k t u w old s
    exact round_fields_code.mp out
  · intro h
    exact ⟨r.n,r.l,r.k,r.t,r.u,r.w,r.x,r.s,round_fields_code.mpr rfl,round_fields_code.mpr h⟩

def RawRoundEdge (M : ZFCModel.{0}) (append p q : M.obj) : Prop :=
  ∃ z x h a b k, p = M.ordered z x ∧ z = M.ordered h a ∧
    RawReplacement M a x b ∧ k = M.ordered h b ∧ M.atPair append k q

/-- Actual raw graph: the selected 3-field II move and prior I subtype
are left untouched, only the literal raw field is replaced, and the
result is appended to the same old history. -/
theorem actual_literal_raw_round_edge {H A X Z J append : M.obj}
    (ap : M.Product H A J) (am : M.Map append J H)
    (stock : ∀ z, M.mem z Z → ∃ h, M.mem h H ∧ ∃ r : GStarRound M,
      z = M.ordered h (packet r) ∧ ∀ x, M.mem x X → M.mem (packet (withRaw r x)) A) :
    ∃ K raw, M.Product Z X K ∧ M.Rel K H raw (RawRoundEdge M append) ∧
      M.Map raw K H ∧
      ∀ h (r : GStarRound M) x, M.mem h H → M.mem (M.ordered h (packet r)) Z →
        M.mem x X → M.mem (packet (withRaw r x)) A →
        M.app raw (M.ordered (M.ordered h (packet r)) x) =
          M.app append (M.ordered h (packet (withRaw r x))) := by
  obtain ⟨K,k⟩ := M.cartesian Z X
  obtain ⟨raw,rr⟩ := M.relate K H (M.env append)
    (fun s => RawRoundEdge M (s 2) (s 0) (s 1))
    (by unfold RawRoundEdge RawReplacement RoundFields; sets16410)
  change M.Rel K H raw (RawRoundEdge M append) at rr
  have rm : M.Map raw K H := (rr.map (by
    intro p hp
    obtain ⟨z,x,hz,hx,rfl⟩ := (k _).mp hp
    obtain ⟨h,hh,r,rfl,hs⟩ := stock _ hz
    have a := (ap _).mpr ⟨h,_,hh,hs _ hx,rfl⟩
    have q := am.2 _ a
    refine ⟨_,q.1,⟨_,x,h,packet r,_,_,rfl,rfl,(replacement_exact _ _ _).mpr rfl,rfl,q.2⟩,?_⟩
    rintro q' _ ⟨z',x',h',a',b',j,e,f,g,rfl,edge⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) f
    have be := (replacement_exact _ _ _).mp g
    rw [be] at edge
    exact (map_at am edge).symm)).1
  refine ⟨K,raw,k,rr,rm,?_⟩
  intro h r x hh hz hx ha
  have jf := (ap _).mpr ⟨h,_,hh,ha,rfl⟩
  have kk := (k _).mpr ⟨_,x,hz,hx,rfl⟩
  exact map_at rm ((rr.2 _ _ kk (am.2 _ jf).1).mpr
    ⟨_,x,h,packet r,_,_,rfl,rfl,(replacement_exact _ _ _).mpr rfl,rfl,(am.2 _ jf).2⟩)

end IU13B1.NativeGstar
