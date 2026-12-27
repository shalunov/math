import IU13BRankPath

/-! Unbounded rank forces a branch at every cluster real of the
constructed family. A Borel constraint on the codes is preserved by
including its detecting covers in the fusion. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}

theorem challenge (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (k : Book M M.omega X K) (sub : M.sub A X)
    (l : tall M M.omega M.omegaOne d H A M.empty) (h : M.Map H X (M.power M.omega)) :
    ∃ G B, Linked M X G ∧ Hits M K G ∧ M.mem B G ∧ M.sub B A ∧
      ∀ x, real M x → Cluster M t H G x → branch M M.omega d x := by
  obtain ⟨V,e,b,o,y,p⟩ := enumerate_book k
  obtain ⟨J,u,B,g,r⟩ := descent w m inj b y sub l
  obtain ⟨G,j,a,q,rows⟩ := r.chain y p
  refine ⟨G,B,j,hit_sub a o,q,g,?_⟩
  intro x hx cl
  obtain ⟨f,hf,l'⟩ := r.union
  refine ⟨f,hf,?_⟩
  intro i hi
  obtain ⟨D,s,z⟩ := r.paths _ hi
  obtain ⟨_,v,u,_,x'⟩ := r.info z
  obtain ⟨hj,y⟩ := m.2 s ((w _).mpr ⟨_,hi,u⟩)
  refine ⟨s,_,u,l' _ _ _ z,y,?_⟩
  obtain ⟨U,c,k⟩ := cylinder top (M.laws.infinity.1.2 _ hj) x
  obtain ⟨α,hα,me⟩ := cl D U ((rows _).mpr ⟨_,_,z⟩) c ((k _).mpr ⟨hx,.self _ _ _⟩)
  obtain ⟨u,f,i,e,n⟩ := x' _ hα
  rw [← map_at m e,← map_at h f] at n
  exact (((k _).mp ((inv_iff h (v _ hα)).mp me)).2 _ ((M.mem_succ _ _).mpr (.inr rfl))).mpr n

theorem borel_bound (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (top : ∀ U, M.mem U t ↔ CantorOpen M U) (B : Generated M (M.power M.omega) t b)
    (a : M.mem A b) (well : ∀ x, M.mem x A → ¬branch M M.omega d x) :
    ∃ β, M.mem β M.omegaOne ∧ ∀ x, M.mem x A → ¬ high M M.omega d x M.empty β := by
  obtain ⟨R,r⟩ := M.relate (M.power M.omega) (M.power M.omega) (M.env A)
    (fun s => s 0 = s 1) (by int16410)
  obtain ⟨H,h,id⟩ := select r (fun x hx => ⟨_,hx,rfl⟩)
  change ∀ x, real M x → x = M.app H x at id
  obtain ⟨C,c,q⟩ := length_book h
  obtain ⟨D,j,v⟩ := detect h top B a
  obtain ⟨K,k,l,n⟩ := join_books c j
  have s := B.sigma.sets _ a
  apply Classical.byContradiction
  intro no
  have tall' : tall M M.omega M.omegaOne d H A M.empty := by
    intro β hβ
    apply Classical.byContradiction
    intro bad
    refine no ⟨β,hβ,fun x hx y => bad ⟨x,x,hx,?_,y⟩⟩
    have pr := (h.2 _ (s _ hx)).2
    rwa [← id _ (s _ hx)] at pr
  obtain ⟨G,S,g,big,u,o,t⟩ := challenge w m inj top k s tall' h
  obtain ⟨x,hx,cl⟩ := cluster_real h top g (q _ (hit_sub big l))
  obtain ⟨V,d,y⟩ := v G x g (hit_sub big n) hx cl
  obtain ⟨z,sz,zv⟩ := g.2.2 _ _ u d
  have za := o _ sz
  have zh := s _ za
  have ch := (h.2 _ zh).2
  have eq : M.atPair H z z := by rwa [← id _ zh] at ch
  exact well x ((y _ zv).mp ⟨_,eq,za⟩) (t _ hx cl)

end Height
end IU13B.ModelBT.Wadge.Rank
