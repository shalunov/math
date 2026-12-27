import IU11121RecursiveAllocate
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {M : V.obj}
variable (slot : Slot V i k K J M) (sc : Schedule V F f g Y D M r)
variable (cw : V.InfiniteCard w) (nw : V.Next w k) (clock : Clock V k i Z f g)
    (pr : ProdSet V.toSets d k Z)
    (sup : ∀ x, V.mem x i → V.sub (V.app F x) k ∧ V.AtMost (V.app F x) w)
    (mf : V.Map F i X)

def Selected (V : ZFCModel.{0}) (i k F Y D α color seed : V.obj) :=
  V.Map α i k ∧ V.InjOn α i ∧ V.Map color i k ∧ V.Map seed i i ∧
    (∀ x, V.mem x i → ¬ V.mem (V.app α x) (V.app F x) ∧
      V.app seed x = V.app Y (V.app α x)) ∧
    ∀ a j, V.mem a D → V.mem j k →
      ∃ x, V.mem x i ∧ V.app color x = j ∧ V.atPair a x (V.app seed x)

include slot sc cw nw clock pr sup mf in
theorem filled (ne : ∃ x, V.mem x i) (large : ∀ e, V.mem e D → Ample V w k i Y e) :
    ∀ n, V.mem n k → ∃ v, V.atPair r n v := by
  intro n hn
  by_contra no
  obtain ⟨H,hH⟩ := V.cut k (V.env r) (fun z => ¬ ∃ v, V.atPair (z 1) (z 0) v) (by sets16410)
  have hit := (hH n).mpr ⟨hn,no⟩
  obtain ⟨l,hl,least⟩ := V.laws.foundation H (fun e => V.laws.empty_spec _ (e ▸ hit))
  obtain ⟨lk,bad⟩ := (hH _).mp hl
  apply bad
  refine allocate slot sc cw nw clock pr sup mf ne large lk ?_
  intro m ml
  by_contra h
  exact least m ml ((hH _).mpr ⟨nw.1.1.1 _ lk _ ml,h⟩)

include slot sc in
theorem extract (n) (h : ∃ v, V.atPair r n v) : ∃ x a j, Entry V r n x a j := by
  obtain ⟨v,m⟩ := h
  obtain ⟨x,z,_,hz,rfl⟩ := (slot.2.1 _).mp ((prod_mem slot.2.2).mp (sc.1 _ m)).2
  obtain ⟨a,j,_,_,rfl⟩ := (slot.1 _).mp hz
  exact ⟨_,_,_,entry m⟩

include slot sc clock in
theorem select_indices (ord : V.Ordinal k) (total : ∀ n, V.mem n k → ∃ v, V.atPair r n v) :
    ∃ α color, V.Map α i k ∧ V.InjOn α i ∧ V.Map color i k ∧
      ∀ x, V.mem x i → Entry V r (V.app f x) x (V.app α x) (V.app color x) := by
  have choose (x) (hx : V.mem x i) : ∃ a j, Entry V r (V.app f x) x a j := by
    obtain ⟨y,a,j,m⟩ := extract slot sc _ (total _ (clock.1.2 _ hx).1)
    obtain rfl := (sc.2.2.1 _ _ _ _ m).1.2.1 _ (clock.1.2 _ hx).2
    exact ⟨_,_,m⟩
  obtain ⟨T,hT⟩ := V.relate i k (push f (V.env r))
    (fun z => ∃ n j, V.atPair (z 2) (z 0) n ∧ Entry V (z 3) n (z 0) (z 1) j)
    (by unfold Entry; sets16410)
  obtain ⟨S,hS⟩ := V.relate i k (push f (V.env r))
    (fun z => ∃ n a, V.atPair (z 2) (z 0) n ∧ Entry V (z 3) n (z 0) a (z 1))
    (by unfold Entry; sets16410)
  obtain ⟨α,ma,ea⟩ := select hT (by
    intro x hx
    obtain ⟨a,j,h⟩ := choose _ hx
    exact ⟨a,(in_slot slot sc h).2.2.1,_,j,(clock.1.2 _ hx).2,h⟩)
  obtain ⟨c,mc,ec⟩ := select hS (by
    intro x hx
    obtain ⟨a,j,h⟩ := choose _ hx
    exact ⟨j,(in_slot slot sc h).2.2.2,_,a,(clock.1.2 _ hx).2,h⟩)
  have read (x) (hx : V.mem x i) : Entry V r (V.app f x) x (V.app α x) (V.app c x) := by
    obtain ⟨a,j,h⟩ := choose _ hx
    obtain ⟨_,_,_,u⟩ := ea _ hx
    obtain ⟨_,_,_,v⟩ := ec _ hx
    have a' : a = V.app α x := ((consistent slot sc ord h u).1 rfl).1
    have j' : j = V.app c x := ((consistent slot sc ord h v).1 rfl).2
    rw [← a',← j']
    exact h
  exact ⟨α,c,ma,fun _ _ hx hy e => (consistent slot sc ord (read _ hx) (read _ hy)).2 e,mc,read⟩

end
end IU11121.Spectra.Recursive
