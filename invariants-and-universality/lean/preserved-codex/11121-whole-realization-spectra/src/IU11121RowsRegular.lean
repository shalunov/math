import IU11121RowsChallenge
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem next_inf (cw : V.InfiniteCard w) (nw : V.Next w k) : V.InfiniteCard k := by
  refine ⟨nw.1,.inr ?_⟩
  rcases cw.2 with rfl|m
  · exact nw.2.1
  exact nw.1.1.1 _ nw.2.1 _ m

theorem bounded_next (cw : V.InfiniteCard w) (nw : V.Next w k) (sm : V.AtMost X w)
    (mf : V.Map f X k) : ∃ z, V.mem z k ∧ ∀ i, V.mem i X → V.mem (V.app f i) z := by
  have ck := next_inf cw nw
  obtain ⟨r,hr⟩ := V.relate X k (V.env f)
    (fun a => ∃ y, V.atPair (a 2) (a 0) y ∧ V.mem (a 1) y) (by sets16410)
  have bound : ∃ y, V.mem y k ∧ ∀ i, V.mem i X → ¬ V.mem y (V.app f i) := by
    by_contra no
    apply smaller nw.1 nw.2.1
    refine cover_bound (M := V) (r := r) cw sm ?_ ?_
    · intro y my
      by_contra bad
      exact no ⟨y,my,fun i mi mh => bad ⟨i,mi,(hr.2 _ _ mi my).mpr ⟨_,(mf.2 _ mi).2,mh⟩⟩⟩
    intro i mi S has
    apply ZFCModel.trans (M := V) _ (below_next nw cw (mf.2 _ mi).1)
    apply sub_bound
    intro z mz
    obtain ⟨mk,m⟩ := (has _).mp mz
    obtain ⟨u,hu,e⟩ := (hr.2 _ _ mi mk).mp m
    exact (map_at mf hu).symm ▸ e
  obtain ⟨y,my,out⟩ := bound
  obtain ⟨z,mz,yz⟩ := larger ck my
  refine ⟨z,mz,?_⟩
  intro i mi
  rcases nw.1.1.2.2 _ _ (mf.2 _ mi).1 my with e|h|h
  · exact e.symm ▸ yz
  · exact (ord_mem nw.1.1 mz).1 _ yz _ h
  exact (out _ mi h).elim

theorem bounded_part (cw : V.InfiniteCard w) (nw : V.Next w k)
    (sj : V.sub s k) (sm : V.AtMost s w) : ∃ z, V.mem z k ∧ V.sub s z := by
  obtain ⟨r,hr⟩ := V.relate s k (V.env k) (fun a => a 0 = a 1) (by sets16410)
  obtain ⟨f,mf,ev⟩ := select hr (fun i mi => ⟨_,sj _ mi,rfl⟩)
  obtain ⟨z,mz,bd⟩ := bounded_next cw nw sm mf
  exact ⟨z,mz,fun i mi => (show i = V.app f i from ev i mi).symm ▸ bd i mi⟩

theorem over_two (ck : V.InfiniteCard k) (ma : V.mem a k) (mb : V.mem b k) :
    ∃ z, V.mem z k ∧ V.mem a z ∧ V.mem b z := by
  rcases ck.1.1.2.2 _ _ ma mb with e|m|m
  · obtain ⟨z,mz,l⟩ := larger ck mb
    exact ⟨z,mz,e.symm ▸ l,l⟩
  · obtain ⟨z,mz,l⟩ := larger ck mb
    exact ⟨z,mz,(ord_mem ck.1.1 mz).1 _ l _ m,l⟩
  obtain ⟨z,mz,l⟩ := larger ck ma
  exact ⟨z,mz,l,(ord_mem ck.1.1 mz).1 _ l _ m⟩

end
end IU11121.Spectra.FreshRows
