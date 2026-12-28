import RelayReachabilityRankNative
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {P T B J x a : V.obj}

theorem ordinal_succ_native {a : V.obj} (h : V.Ordinal a) : V.Ordinal (V.succ a) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    apply (V.mem_succ _ _).mpr
    exact .inl (((V.mem_succ _ _).mp hx).elim (fun u => h.1 _ u _ hy) (fun eq => eq ▸ hy))
  · intro x hx
    exact ((V.mem_succ _ _).mp hx).elim (h.2.1 _) (fun eq => eq.symm ▸ h.1)
  · intro x y hx hy
    rcases (V.mem_succ _ _).mp hx with u|rfl <;>
      rcases (V.mem_succ _ _).mp hy with w|rfl
    · exact h.2.2 _ _ u w
    · exact .inr (.inl u)
    · exact .inr (.inr w)
    · exact .inl rfl

theorem union_ordinals_native {S : V.obj} (h : ∀ x, V.mem x S → V.Ordinal x) :
    V.Ordinal (V.sUnion S) := by
  have parts (x) (hx : V.mem x (V.sUnion S)) : V.Ordinal x := by
    obtain ⟨Y,hy,xy⟩ := (V.laws.union_spec _ _).mp hx
    exact ord_mem (h _ hy) xy
  refine ⟨?_,fun x hx => (parts _ hx).1,fun x y hx hy => ord_trichotomy_native (parts x hx) (parts y hy)⟩
  intro x hx y yx
  obtain ⟨D,d,z⟩ := (V.laws.union_spec _ _).mp hx
  exact (V.laws.union_spec _ _).mpr ⟨D,d,(h _ d).1 _ z _ yx⟩

theorem rank_region_global (V : ZFCModel.{0}) (P T B J : V.obj) :
    ∃ G K F, ReachRank V P T B J G K F ∧
      ∀ x, V.mem x G ↔ ∃ a, LeastReachRank V P T B J x a := by
  obtain ⟨G,g⟩ := V.cut P (push P (push T (push B (V.env J))))
    (fun s => ∃ a, LeastReachRank V (s 1) (s 2) (s 3) (s 4) (s 0) a)
    (by apply D.some; exact leastReachRank_D V 2 3 4 5 1 0)
  change ∀ x, V.mem x G ↔ V.mem x P ∧ ∃ a, LeastReachRank V P T B J x a at g
  have gs (x) : V.mem x G ↔ ∃ a, LeastReachRank V P T B J x a := by
    refine (g _).trans ⟨And.right,?_⟩
    rintro ⟨a,⟨⟨A,K,F,k,m⟩,u⟩⟩
    exact ⟨k.2.1 _ (pair_domain k.2.2.1.map m).1,a,⟨⟨A,K,F,k,m⟩,u⟩⟩
  obtain ⟨φ,sem⟩ := leastReachRank_D V 2 3 4 5 1 0
  let p := push P (push T (push B (V.env J)))
  have sentence (x a) : φ.holds V.mem (push a (push x p)) ↔ LeastReachRank V P T B J x a :=
    sem _
  obtain ⟨S,s⟩ := V.laws.replacement φ p G (by
    intro x gx
    obtain ⟨a,h⟩ := (gs _).mp gx
    exact ⟨a,(sentence _ _).mpr h,fun b w => ((sentence _ _).mp w).unique h⟩)
  have so (a) (ha : V.mem a S) : V.Ordinal a := by
    obtain ⟨x,_,w⟩ := (s _).mp ha
    exact ((sentence _ _).mp w).1.ordinal
  have u := union_ordinals_native so
  let K := V.succ (V.sUnion S)
  have Kord : V.Ordinal K := ordinal_succ_native u
  have rankBound (x a) (gx : V.mem x G) (a₀ : LeastReachRank V P T B J x a) : V.mem a K := by
    have q := (s _).mpr ⟨x,gx,(sentence _ _).mpr a₀⟩
    rcases ord_compare (so _ q) u with incl|lt
    · have eq := V.laws.ext a (V.sUnion S)
          (fun j => ⟨fun j₀ => (V.laws.union_spec _ _).mpr ⟨a,q,j₀⟩,incl j⟩)
      exact (V.mem_succ _ _).mpr (.inr eq)
    · exact (V.mem_succ _ _).mpr (.inl lt)
  obtain ⟨F,f⟩ := V.relate G K p
    (fun s => LeastReachRank V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (leastReachRank_D V 5 6 7 8 0 1)
  change V.Rel G K F (LeastReachRank V P T B J) at f
  have fm := (f.map (fun x gx => by
    obtain ⟨a,ar⟩ := (gs _).mp gx
    exact ⟨a,rankBound _ _ gx ar,ar,fun b _ br => br.unique ar⟩)).1
  refine ⟨G,K,F,⟨Kord,fun _ h => ((g _).mp h).1,LevyGraph.of_map fm,?_⟩,gs⟩
  intro x a r
  obtain ⟨gx,ka⟩ := pair_domain fm r
  have move := ((f.2 _ _ gx ka).mp r).step
  have edge (y b) (xy : V.atPair J x y) (br : LeastReachRank V P T B J y b)
      (ba : V.mem b a) : RankEdge V J G F x a y := by
    have yg := (gs _).mpr ⟨b,br⟩
    exact ⟨yg,xy,b,(f.2 _ _ yg (rankBound _ _ yg br)).mpr br,ba⟩
  rcases move with base|⟨lead,y,b,xy,br,ba⟩|⟨reply,m⟩
  · exact .inl base
  · exact .inr (.inl ⟨lead,y,edge _ _ xy br ba⟩)
  · exact .inr (.inr ⟨reply,fun y py xy => by
      obtain ⟨b,br,ba⟩ := m _ py xy
      exact edge _ _ xy br ba⟩)

end IU13B2.Dyadic.InternalTree.Loom
