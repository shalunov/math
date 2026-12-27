import P223Rebase
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}

/-- Every observation in the counterexample is tied to this particular
input graph, including on the conull domain shared by the two signs. -/
def Anchored (Y : M.obj) (x : Real M) :=
  ∃ G C E, Obstruction x 1 G C E ∧ ∀ z v, GoodAt G E z v →
    degree (stripe v 0) = value Y x z ∧ ¬Cone M x (value Y x z)

theorem single_size (d : M.obj) : card M (single M d) = 1 := by
  obtain ⟨g,h⟩ := seq_exists M (f:=fun _ => d) (by fo)
  have s : Len M (single M d) 1 :=
    ⟨g,fun _ => single_mem.trans
      ⟨fun e => ⟨0,next _,(h _).trans e.symm⟩,fun ⟨i,_,e⟩ => e.symm.trans (h _)⟩⟩
  apply Smallest.eq (card_spec (single_fin _ _))
  refine ⟨s,?_⟩
  rintro j hj ⟨_,l⟩
  obtain ⟨i,hi,_⟩ := (l d).mp (single_mem.mpr rfl)
  exact lt0 i (tll hi (ltS.mp hj))

theorem anchor (ad : AD M) (f : isMap M Y) (h : DiffuseLaw Y x)
    (n : ¬charged Y x (degree x)) : Anchored Y x := by
  have avoid : AE M (fun z => ¬Cone M x (value Y x z)) :=
    not_not.mp (mt (charge_cone _ _ _).mpr n)
  have p : AE M (fun z => card M (out (pruneBase x (graphOne M Y)) x z) = 1) := by
    apply avoid.imp
    intro z k
    have e : out (pruneBase x (graphOne M Y)) x z = single M (value Y x z) := by
      apply M.ext
      intro d
      rw [out,pruning,graphOne_at,single_mem,single_mem]
      exact ⟨And.left,fun u => ⟨u,u.symm ▸ k⟩⟩
    rw [e,single_size]
  obtain ⟨G,C,B,b,s,q⟩ := localize ad (pruned (graphOne_unary f) x) x p
  have l (z v) (t : GoodAt G B z v) (i : N M) (hi : i < 1) :
      degree (stripe v i) = value Y x z ∧ ¬Cone M x (value Y x z) := by
    have a := ((q _ _ t.1 t.2).1 _).mpr ⟨i,hi,rfl⟩
    rw [out,pruning,graphOne_at,single_mem] at a
    exact ⟨a.1,fun k => a.2 (by rw [a.1]; exact k)⟩
  have r (z w u v) (a : GoodAt G B z u) (t : GoodAt G B w v)
      (e : degree (join x z) = degree (join x w)) (i : N M) (hi : i < 1) :
      ∃ j, j < (1 : N M) ∧ degree (stripe u i) = degree (stripe v j) := by
    refine ⟨0,next _,?_⟩
    rw [(l _ _ a i hi).1,(l _ _ t 0 (next _)).1,value,value,e]
  refine ⟨G,C,B,⟨next _,b,s,fun z v t => (q z v t.1 t.2).2,r,?_,?_,?_⟩,
    fun z v t => l z v t 0 (next _)⟩
  · intro d
    exact (h d).imp fun _ a _ t _ hi e => a ((l _ _ t _ hi).1.symm.trans e)
  · have a := outside_small ad s
    apply (a.both (other_ae a)).imp
    rintro z ⟨u,v⟩
    obtain ⟨y,u'⟩ := b.2.1 z
    obtain ⟨w,v'⟩ := b.2.1 (opposite z)
    exact ⟨y,w,⟨u,u'⟩,⟨v,v'⟩,r _ _ _ _ ⟨u,u'⟩ ⟨v,v'⟩ (jcong rfl (other_degree z).symm)⟩
  intro z v w t _ i j hi _ e _ _ _ run
  exact (l z v t i hi).2 ⟨_,(l z v t i hi).1,decode_pair e run⟩

theorem anchored_site (ad : AD M) (c : CountableIn M I) (y : OneOutput M I Y)
    (hi : M.mem i I) (h : Positive M (extended M I) (changed M I a Y i)) (n : ¬Hit M I a Y i) :
    Typical M (erase M I i) (fun r => AE M (fun u =>
      Anchored (inserted M I a Y i r) (join (row M a i) u))) :=
  (site_failure ad c y hi h n).imp fun r _ t => t.imp fun _ k =>
    anchor ad (insert_isMap y a i r) k.1 k.2

end IU223FO.Project
