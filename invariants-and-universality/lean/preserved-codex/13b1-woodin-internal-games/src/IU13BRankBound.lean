import IU13BRankDetect

/-! Borel boundedness for the test family of descending ordinal trees.
A hypothetical uncountable set of successful indices would give both
a real inside the Borel set and an actual branch through that real. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}

theorem hit_branch (w : words M F) (m : M.Map d F M.omega) (c : family M d E H)
    (top : ∀ U, M.mem U t ↔ CantorOpen M U) (k : Book M M.omega M.omegaOne K)
    (a : M.sub A M.omegaOne) (l : ¬M.AtMost A M.omega) :
    ∃ G x, Linked M M.omegaOne G ∧ Hits M K G ∧ M.mem A G ∧
      real M x ∧ Cluster M t H G x ∧ branch M M.omega d x := by
  obtain ⟨C,r,z⟩ := length_book c.reals
  obtain ⟨U,v,j,i⟩ := join_books k r
  obtain ⟨V,e,b,o,y,p⟩ := enumerate_book v
  obtain ⟨_,_,f⟩ := make_orbit c b y a l
  obtain ⟨G,g,h,s,u⟩ := f.chain y p
  have n := hit_sub h o
  obtain ⟨x,hx,cl⟩ := cluster_real c.reals top g (z G (hit_sub n i))
  exact ⟨G,x,g,hit_sub n j,s,hx,cl,f.branch_at w m c top u hx cl⟩

theorem bounded (w : words M F) (m : M.Map d F M.omega) (c : family M d E H)
    (top : ∀ U, M.mem U t ↔ CantorOpen M U) (B : Generated M (M.power M.omega) t b)
    (s : M.mem S b) (well : ∀ x, M.mem x S → ¬branch M M.omega d x)
    (a : M.sub A M.omegaOne) (inS : ∀ α, M.mem α A → M.mem (M.app H α) S) :
    M.AtMost A M.omega := by
  apply Classical.byContradiction
  intro l
  obtain ⟨K,k,h⟩ := detect c.reals top B s
  obtain ⟨G,x,g,r,j,hx,cl,y⟩ := hit_branch w m c top k a l
  obtain ⟨D,d,v⟩ := h G x g r hx cl
  obtain ⟨α,hα,u⟩ := g.2.2 _ _ j d
  exact well _ ((v _ u).mp ((inv_iff c.reals (a _ hα)).mpr (inS _ hα))) y

theorem index_bound (a : M.sub A M.omegaOne) (k : M.AtMost A M.omega) :
    ∃ β, M.mem β M.omegaOne ∧ M.sub A β := by
  apply Classical.byContradiction
  intro no
  obtain ⟨R,h⟩ := M.relate A M.omegaOne (M.env A)
    (fun s => M.mem (s 1) (s 0)) (by int16410)
  change M.Rel A M.omegaOne R (fun α β => M.mem β α) at h
  have u : ∀ β, M.mem β M.omegaOne → ∃ α, M.mem α A ∧ M.mem β α := by
    intro β hβ
    apply Classical.byContradiction
    intro none
    obtain ⟨γ,hγ,j⟩ := larger (first M) hβ
    refine no ⟨γ,hγ,?_⟩
    intro α hα
    rcases (first M).1.1.2.2 _ _ (a _ hα) hβ with e|e|e
    · exact e.symm ▸ j
    · exact (first M).1.1.2.1 _ hγ _ j _ e
    · exact (none ⟨α,hα,e⟩).elim
  obtain ⟨α,v,r⟩ := cofinal_cell h k u
  obtain ⟨γ,hγ,p,q⟩ := r α (a _ v)
  exact not_self M _ ((first M).1.1.2.1 _ hγ _ p _ q)

theorem ordinal_bound (w : words M F) (m : M.Map d F M.omega) (c : family M d E H)
    (top : ∀ U, M.mem U t ↔ CantorOpen M U) (B : Generated M (M.power M.omega) t b)
    (s : M.mem S b) (well : ∀ x, M.mem x S → ¬branch M M.omega d x) :
    ∃ β, M.mem β M.omegaOne ∧ ∀ α, M.mem α M.omegaOne →
      M.mem (M.app H α) S → M.mem α β := by
  obtain ⟨A,g⟩ := M.cut M.omegaOne (push H (M.env S))
    (fun s => ∃ x, M.atPair (s 1) (s 0) x ∧ M.mem x (s 2)) (by int16410)
  change ∀ α, M.mem α A ↔ M.mem α M.omegaOne ∧ ∃ x, M.atPair H α x ∧ M.mem x S at g
  have a : M.sub A M.omegaOne := fun _ x => ((g _).mp x).1
  have k := bounded w m c top B s well a (fun α h => by
    obtain ⟨_,_,p,q⟩ := (g α).mp h
    rw [map_at c.reals p]
    exact q)
  obtain ⟨β,v,r⟩ := index_bound a k
  exact ⟨β,v,fun α h q => r _ ((g _).mpr ⟨h,_,(c.reals.2 _ h).2,q⟩)⟩

end IU13B.ModelBT.Wadge.Rank
