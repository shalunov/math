import IU1772ResolveUnion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

theorem small_square (W : Space M) (H : Hyp M D L)
    (hn : Indexed M n) (reg : Regular M n) (hi : i ∈ n) : SmallIn M n (prod i i) := by
  have im := W.down hn.1 hi
  have m := indexed_part W hn reg.1.1 hi
  have sq := Indexed.product W H m m
  let R := pairSep (fun j a => ∃ y ∈ i, a = pair j y) i (prod i i)
  have v := two im im
  have rm : R ∈ M := relation W im sq.1 v _
    (Test.someIn W (parameter v 0).up.up (Test.pairIs W Slot.new.up.up Slot.new Slot.new.up))
  have sm : ∀ j ∈ i, SmallIn M n (payload (prod i i) R j) := by
    intro j hj
    have pm := payload_mem' W sq.1 rm (W.down im hj)
    let F := pairSep (fun a y => a = pair j y) (prod i i) i
    have u := two im (W.down im hj)
    have fm : F ∈ M := relation W sq.1 im u _
      (Test.pairIs W (parameter u 1).up.up Slot.new Slot.new.up)
    refine ⟨i,hi,reg.1.1.sub hi,thin_relation W pm m fm ?_ ?_⟩
    · intro x hx
      obtain ⟨xa,r⟩ := payload_iff.mp hx
      obtain ⟨_,_,y,hy,k⟩ := rel_pair.mp r
      exact ⟨y,hy,rel_pair.mpr ⟨xa,hy,k⟩⟩
    exact fun _ _ _ p q => (rel_pair.mp p).2.2.trans (rel_pair.mp q).2.2.symm
  refine small_sub W hn.1 (regular_sum W H hn reg sq rm hi sm) sq.1 ?_
  intro a ha
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp ha
  exact collect_iff.mpr ⟨ha,x,hx,rel_pair.mpr ⟨hx,ha,y,hy,rfl⟩⟩

theorem square (W : Space M) (H : Hyp M D L) (hn : Indexed M n)
    (reg : Regular M n) (dn : D ∈ n) (hi : i ∈ D) : Below M (prod n n) n := by
  have sq := Indexed.product W H hn hn
  have o := reg.1.1
  let R := pairSep (fun j a => a ∈ prod j j) n (prod n n)
  have rm : R ∈ M := relation W hn.1 sq.1 (two hn.1 hn.1) _
    (Test.prod W Slot.new.up Slot.new.up Slot.new)
  have sm : ∀ j ∈ n, SmallIn M n (payload (prod n n) R j) :=
    fun _ k => small_sub W hn.1 (small_square W H hn reg k)
      (payload_mem' W sq.1 rm (W.down hn.1 k)) (fun _ e => (rel_pair.mp (payload_iff.mp e).2).2.2)
  refine restrict_below W sq.1 (collect_mem W sq.1 hn.1 rm) hn.1 ?_ (full_sum W H hn reg sq rm sm)
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hp
  have m : ∃ z ∈ n, x ∈ z ∧ y ∈ z := by
    have l := fun {a} (e : a ∈ n) => larger W H.index dn hi hn.1 reg e
    rcases o.2.2 _ hx _ hy with k|k|k
    · obtain ⟨z,hz,e⟩ := l hy
      exact ⟨z,hz,o.2.1 _ hz _ e _ k,e⟩
    · obtain ⟨z,hz,e⟩ := l hy
      exact ⟨z,hz,k.symm ▸ e,e⟩
    obtain ⟨z,hz,e⟩ := l hx
    exact ⟨z,hz,e,o.2.1 _ hz _ e _ k⟩
  obtain ⟨z,hz,k,l⟩ := m
  exact collect_iff.mpr ⟨hp,z,hz,rel_pair.mpr ⟨hz,hp,pair_mem_prod.mpr ⟨k,l⟩⟩⟩

theorem previous (W : Space M) (ht : t ∈ M) (nt : Next M n t) (hb : b ∈ t) : Below M b n := by
  have o := nt.2.1.1
  have hm := W.down ht nt.1
  induction b using ZFSet.inductionOn with
  | _ b ih =>
    have bm := W.down ht hb
    rcases o.2.2 _ hb _ nt.1 with l|l|l
    · exact identity_below W bm (fun _ m => o.2.1 _ nt.1 _ l _ m)
    · exact identity_below W bm (fun _ m => l ▸ m)
    have p : ∃ j ∈ b, Below M b j := by
      by_contra! no
      exact nt.2.2 b hb ⟨l,o.sub hb,no⟩
    obtain ⟨j,hj,k⟩ := p
    exact compose_injections W bm (W.down bm hj) hm k (ih _ hj (o.1 _ hb _ hj))

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
