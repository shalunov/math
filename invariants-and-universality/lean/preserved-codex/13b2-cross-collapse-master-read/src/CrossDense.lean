import CrossGeneric
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open StemCode FixLabels
variable {P L D : M.obj} {A : Stock M}

theorem maximal_inside (ho : OrderOn M A.Q L) (d : DenseOn M A.Q L D) :
    ∃ U, M.sub U D ∧ Maximal A L U := by
  obtain ⟨c,hc⟩ := M.relate D D (push A.Q (M.env L))
    (fun s => ∃ r, M.mem r (s 2) ∧ M.atPair (s 3) r (s 0) ∧ M.atPair (s 3) r (s 1))
    (by int16410)
  change M.Rel D D c (common M A.Q L) at hc
  obtain ⟨U,b,i,k⟩ := independent D c (fun x h => by
    have r := ho.refl x (d.1 x h)
    exact (hc.2 _ _ h h).mpr ⟨x,d.1 x h,r,r⟩) (fun x y hx hy e => by
      obtain ⟨r,hr,p,q⟩ := (hc.2 _ _ hx hy).mp e
      exact (hc.2 _ _ hy hx).mpr ⟨r,hr,q,p⟩)
  refine ⟨U,b,⟨fun _ h => d.1 _ (b _ h),fun _ _ h l w =>
    i _ _ h l ((hc.2 _ _ (b _ h) (b _ l)).mpr w)⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,f⟩ := d.2 x hx
  obtain ⟨z,hz,r⟩ := k _ hy
  obtain ⟨t,ht,e,w⟩ := (hc.2 _ _ (b _ hz) hy).mp r
  exact ⟨z,hz,t,ht,ho.transitive _ _ _ ht (d.1 _ hy) hx w f,e⟩

theorem meet_predense {R : IU11121.Forcing.Order M.toSets} (p : Presentation R)
    {G : Set M.obj} (g : Generic R G)
    (k : ∀ x, R.valid x → ∃ y, M.mem y D ∧ Bound (W := M) R x y) :
    ∃ y, M.mem y D ∧ y ∈ G := by
  obtain ⟨B,b⟩ := M.cut p.carrier (push D (M.env p.edges))
    (fun s => ∃ y, M.mem y (s 1) ∧ M.atPair (s 2) (s 0) y) (by int16410)
  have d : DenseOn M p.carrier p.edges B := by
    refine ⟨fun t h => ((b t).mp h).1,?_⟩
    intro x hx
    obtain ⟨y,hy,z,l,m⟩ := k _ ((p.valid _).mp hx)
    exact ⟨z,(b z).mpr ⟨(p.valid _).mpr l.1,y,hy,(p.edge _ _).mpr m⟩,(p.edge _ _).mpr l⟩
  obtain ⟨x,hx,h⟩ := (to_meets p g).meets _ d
  obtain ⟨y,hy,l⟩ := ((b _).mp hx).2
  exact ⟨y,hy,g.weaker _ h _ ((p.edge _ _).mp l)⟩

end IU13B2.Dyadic.Cross
