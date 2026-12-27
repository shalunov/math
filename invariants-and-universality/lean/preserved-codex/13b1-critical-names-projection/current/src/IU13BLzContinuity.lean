import IU13BLzOpen

/-! The two graph coordinates and the value map use the same countable
family of small positive radii. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {L : Line M} {t b P T g A X U V : M.obj}

theorem point_near (l : L.Valid) {x q} (hx : M.mem x L.X) (hq : L.lt L.z q) :
    Near M L.plus L.order q x x :=
  (near_iff l hx hx (less l hq).2).mpr ⟨lt_add l hx hq,lt_add l hx hq⟩

theorem line_detect (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (B : Generated M L.X t b) (hg : M.Map g X L.X) (ha : M.mem A b) :
    Good M M.omega X L.X t g A := by
  apply good_borel hg B _ ha
  intro W hw
  obtain ⟨R,hr,r,small⟩ := arch_radii l
  obtain ⟨k,h⟩ := M.relate R X (push g (push L.X (push L.plus (push L.order (M.env W)))))
    (fun a => ∀ y z, M.atPair (a 2) (a 1) y → M.mem z (a 3) →
      Near M (a 4) (a 5) (a 0) y z → M.mem z (a 6))
    (by apply D.every; apply D.every; apply D.imp; · apply D.atPair
        apply D.imp; · apply D.atom
        apply D.imp; · apply def_near
        apply D.atom)
  change M.Rel R X k (fun q x => ∀ y z, M.atPair g x y → M.mem z L.X →
    Near M L.plus L.order q y z → M.mem z W) at h
  refine good_of_cores h hr hw ?_ ?_ ?_
  · intro x hx m
    obtain ⟨d,p,u⟩ := shrink l top hw ((inv_iff hg hx).mp m)
    obtain ⟨q,hq,f⟩ := small _ p
    refine ⟨q,hq,fun y z a hz n => ?_⟩
    rw [← map_at hg a] at n
    exact u q (r _ hq) f z hz n
  · intro q hq x hx a
    obtain ⟨m,n⟩ := hg.2 x hx
    exact ⟨_,n,a _ _ n m (point_near l m (r _ hq))⟩
  · intro y hy a q hq
    obtain ⟨D,m,n,u⟩ := around l top hy (r _ hq)
    exact ⟨D,m,n,fun _ _ p ⟨w,z,i⟩ => a (p _ _ z hy (u w i))⟩

theorem rectangle (top : ∀ U, M.mem U t ↔ L.Open U)
    (hp : M.Product L.X L.X P) (hU : M.mem U t) (hV : M.mem V t) :
    ∃ W, OpenSquare M P t W ∧ M.Product U V W ∧
      ∀ x y, M.atPair W x y ↔ M.mem x U ∧ M.mem y V := by
  obtain ⟨W,w⟩ := M.cartesian U V
  have p (x y) : M.atPair W x y ↔ M.mem x U ∧ M.mem y V := by
    constructor
    · intro m
      obtain ⟨a,b,ha,hb,e⟩ := (w _).mp m
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact ⟨ha,hb⟩
    · exact fun m => (w _).mpr ⟨_,_,m.1,m.2,rfl⟩
  refine ⟨W,⟨?_,fun _ _ m => ⟨U,V,hU,hV,((p _ _).mp m).1,((p _ _).mp m).2,
    fun _ _ a b => (p _ _).mpr ⟨a,b⟩⟩⟩,w,p⟩
  intro z m
  obtain ⟨x,y,a,b,e⟩ := (w _).mp m
  exact (hp _).mpr ⟨_,_,((top _).mp hU).1 _ a,((top _).mp hV).1 _ b,e⟩

theorem graph_detect (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (hp : M.Product L.X L.X P) (tp : ∀ W, M.mem W T ↔ OpenSquare M P t W)
    (hg : M.Map g X P) (ha : BorelSquare M P t A) :
    Good M M.omega X P T g A := by
  obtain ⟨s,hs⟩ := generated M fun W m => ((tp W).mp m).1
  apply good_borel hg hs _ (ha.2 s hs.sigma fun W w => hs.opens _ ((tp _).mpr w))
  intro W hw
  obtain ⟨R,hr,r,small⟩ := arch_radii l
  obtain ⟨k,h⟩ := M.relate R X (push g (push L.X (push L.plus (push L.order (M.env W)))))
    (fun a => ∀ p x y z u, M.atPair (a 2) (a 1) p → p = M.ordered x y →
      M.mem z (a 3) → M.mem u (a 3) → Near M (a 4) (a 5) (a 0) x z →
      Near M (a 4) (a 5) (a 0) y u → M.atPair (a 6) z u)
    (by repeat first | apply D.every | apply D.imp | apply D.atom | apply D.atPair |
          apply D.orderedEq | apply def_near)
  change M.Rel R X k (fun q i => ∀ p x y z u, M.atPair g i p → p = M.ordered x y →
    M.mem z L.X → M.mem u L.X → Near M L.plus L.order q x z →
    Near M L.plus L.order q y u → M.atPair W z u) at h
  refine good_of_cores h hr hw ?_ ?_ ?_
  · rintro i _ ⟨p,m,w⟩
    obtain ⟨x,y,_,_,rfl⟩ := (hp _).mp (pair_domain hg m).2
    obtain ⟨U,V,u,v,a,b,f⟩ := ((tp _).mp hw).2 _ _ w
    obtain ⟨d,t',l'⟩ := shrink l top u a
    obtain ⟨e,k',r'⟩ := shrink l top v b
    obtain ⟨c,hc,le,ri⟩ := min_two l t' k'
    obtain ⟨q,hq,gq⟩ := small _ hc
    refine ⟨q,hq,?_⟩
    rintro _ x' y' z w' j rfl hz hw' n1 n2
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((map_at hg j).symm.trans (map_at hg m))
    exact f _ _ (l' _ (r _ hq) (le.elim (fun e' => e' ▸ gq) (chain_lt l gq)) _ hz n1)
      (r' _ (r _ hq) (ri.elim (fun e' => e' ▸ gq) (chain_lt l gq)) _ hw' n2)
  · intro q hq i hi a
    obtain ⟨m,n⟩ := hg.2 i hi
    obtain ⟨x,y,hx,hy,e⟩ := (hp _).mp m
    rw [e] at n
    exact ⟨_,n,a _ _ _ _ _ n rfl hx hy (point_near l hx (r _ hq)) (point_near l hy (r _ hq))⟩
  · intro p m n q hq
    obtain ⟨x,y,hx,hy,rfl⟩ := (hp _).mp m
    obtain ⟨U,hu,a,c⟩ := around l top hx (r _ hq)
    obtain ⟨V,hv,b,d⟩ := around l top hy (r _ hq)
    obtain ⟨W',s',w,f⟩ := rectangle top hp hu hv
    refine ⟨W',(tp _).mpr s',(f _ _).mpr ⟨a,b⟩,?_⟩
    rintro i _ j ⟨p',u,v⟩
    obtain ⟨x',y',hx',hy',e⟩ := (w _).mp v
    exact n (j _ _ _ _ _ u e hx hy (c _ hx') (d _ hy'))

end IU13B.ModelBT.Line.Lz
