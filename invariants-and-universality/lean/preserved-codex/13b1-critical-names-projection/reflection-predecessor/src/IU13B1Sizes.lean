import IU13B1Measure

/-! Cardinal arithmetic of the actual internal deciding sets. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {k U d A B I R : M.obj}

theorem max_index (o : M.Ordinal k) (a : M.mem A k) (b : M.mem B k) :
    ∃ I, M.mem I k ∧ M.sub A I ∧ M.sub B I := by
  rcases o.2.2 _ _ a b with h|h|h
  · exact ⟨B,b,fun _ e => h ▸ e,fun _ e => e⟩
  · exact ⟨B,b,o.2.1 _ b _ h,fun _ e => e⟩
  · exact ⟨A,a,fun _ e => e,o.2.1 _ a _ h⟩

theorem common_bound (o : M.Ordinal k) (w : M.mem M.omega k)
    (u : Small M k A) (v : Small M k B) :
    ∃ d, M.mem d k ∧ M.InfiniteCard d ∧ M.AtMost A d ∧ M.AtMost B d := by
  obtain ⟨x,hx,l⟩ := u
  obtain ⟨y,hy,r⟩ := v
  obtain ⟨z,hz,p,q⟩ := max_index o hx hy
  obtain ⟨t,ht,a,b⟩ := max_index o hz w
  obtain ⟨d,c,e,kd⟩ := initial (ord_mem o ht)
  have h : M.mem d k := kd.elim (fun s => s ▸ ht) fun s => o.1 _ ht _ s
  have le := small_of_equinum e
  have inf : M.InfiniteCard d := by
    refine ⟨c,?_⟩
    rcases o.2.2 _ _ w h with l|l|l
    · exact .inl l.symm
    · exact .inr l
    · exact (smaller M.omega_card l (trans (sub_bound b) le)).elim
  exact ⟨_,h,inf,trans l (trans (sub_bound p) (trans (sub_bound a) le)),
    trans r (trans (sub_bound q) (trans (sub_bound a) le))⟩

theorem small_product (o : M.Ordinal k) (w : M.mem M.omega k)
    (u : Small M k A) (v : Small M k B) (prod : M.Product A B I) : Small M k I := by
  obtain ⟨d,h,i,l,r⟩ := common_bound o w u v
  obtain ⟨P,p⟩ := M.cartesian d d
  exact ⟨d,h,trans (product_bound prod p l r) (square i p)⟩

end IU13B1.Large
