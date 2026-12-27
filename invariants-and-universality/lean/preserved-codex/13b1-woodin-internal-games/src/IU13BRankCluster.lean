import IU13BRankUnion

/-! Countably many covers by cylinders supply the cluster real of any
linked family. This obtains a real in M even if the model is externally
ill-founded. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
variable {G : M.obj}

def stable (M : ZFCModel.{u}) (H G : M.obj) :=
  ∀ n, M.mem n M.omega → ∃ D, M.mem D G ∧ ∀ α β, M.mem α D → M.mem β D →
    same M n (M.app H α) (M.app H β)

theorem length_book (h : M.Map H X (M.power M.omega)) :
    ∃ K, Book M M.omega X K ∧ ∀ G, Hits M K G → stable M H G := by
  obtain ⟨I,k,q⟩ := short_reals M
  obtain ⟨J,l⟩ := M.cartesian M.omega I
  obtain ⟨R,r⟩ := M.relate J X (M.env H)
    (fun a => ∃ n s x, a 0 = M.ordered n s ∧ M.atPair (a 2) (a 1) x ∧ part M n x s)
    (by unfold part; int16410)
  change M.Rel J X R (fun j α =>
    ∃ n s x, j = M.ordered n s ∧ M.atPair H α x ∧ part M n x s) at r
  obtain ⟨K,b,p⟩ := Sep.requirements (X := X) (R := R) k (fun n hn α hα => by
    obtain ⟨s,_,w⟩ := truncate hn (M.app H α)
    have hs := (q _).mpr ⟨n,hn,show M.sub s n from fun _ m => ((w _).mp m).1⟩
    exact ⟨s,hs,_,rfl,(r.2 _ _ ((l _).mpr ⟨n,s,hn,hs,rfl⟩) hα).mpr
      ⟨n,s,_,rfl,(h.2 _ hα).2,w⟩⟩)
  refine ⟨K,b,?_⟩
  intro G g n hn
  obtain ⟨D,s,d,hs,t⟩ := p G g n hn
  have uniform (α) (m : M.mem α D) : part M n (M.app H α) s := by
    obtain ⟨_,rfl,a⟩ := t _ m
    obtain ⟨i,j,_,hx,e⟩ := r.1 _ a
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    obtain ⟨_,_,x,f,u,v⟩ := (r.2 _ _ ((l _).mpr ⟨n,s,hn,hs,rfl⟩) hx).mp a
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) f
    rw [map_at h u]
    exact v
  refine ⟨D,d,?_⟩
  intro α β hα hβ i hi
  exact ⟨fun e => ((uniform _ hβ i).mp ((uniform _ hα i).mpr ⟨hi,e⟩)).2,
    fun e => ((uniform _ hα i).mp ((uniform _ hβ i).mpr ⟨hi,e⟩)).2⟩

theorem cluster_real (h : M.Map H X (M.power M.omega)) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (link : Linked M X G) (s : stable M H G) :
    ∃ x, real M x ∧ Cluster M t H G x := by
  obtain ⟨x,q⟩ := M.cut M.omega (push G (M.env H))
    (fun a => ∃ D, M.mem D (a 1) ∧ ∀ α y, M.mem α D → M.atPair (a 2) α y → M.mem (a 0) y)
    (by int16410)
  change ∀ i, M.mem i x ↔ M.mem i M.omega ∧ ∃ D, M.mem D G ∧
    ∀ α y, M.mem α D → M.atPair H α y → M.mem i y at q
  refine ⟨x,(M.laws.power_spec _ _).mpr (fun _ g => ((q _).mp g).1),?_⟩
  intro D U d u m
  obtain ⟨n,hn,v⟩ := ((top _).mp u).2 _ m
  obtain ⟨B,b,j⟩ := s _ hn
  obtain ⟨α,hα,k⟩ := link.2.2 _ _ d b
  have p := link.2.1 _ d _ hα
  refine ⟨α,hα,(inv_iff h p).mpr (v _ (h.2 _ p).1 ?_)⟩
  intro i hi
  constructor
  · intro t
    obtain ⟨_,C,c,r⟩ := (q i).mp t
    obtain ⟨β,m,l⟩ := link.2.2 _ _ b c
    exact (j _ _ k m _ hi).mpr (r _ _ l (h.2 _ (link.2.1 _ c _ l)).2)
  · intro t
    refine (q _).mpr ⟨M.omega_ord.1 _ hn _ hi,B,b,?_⟩
    intro β y g e
    rw [← map_at h e]
    exact (j _ _ k g _ hi).mp t

end IU13B.ModelBT.Wadge.Rank
