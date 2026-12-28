import IU1636Charts

/-! Internal counting space for two binary operations. Bijections
are graphs in the quotient, also for the powersets. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {D X Y : Obj U}

theorem power_transport (h : Equip X Y) : Equip (power X) (power Y) := by
  obtain ⟨G,s,j⟩ := h
  obtain ⟨F,f,k⟩ := inverse U s j
  obtain ⟨H,a,l⟩ := pull_graph G X Y
  apply equip_symm U
  refine ⟨H,⟨a,?_⟩,⟨a,?_⟩⟩
  · intro T ht
    obtain ⟨B,hB⟩ := pull_exists F Y T
    have hb := (mem_power U Y B).mpr (fun y hy => ((hB y).mp hy).1)
    obtain ⟨C,_,ec⟩ := a.value hb
    suffices C = T by exact ⟨B,hb,this ▸ ec⟩
    refine ext U fun x => ?_
    by_cases hx : x ∈ X
    · obtain ⟨y,_,ey⟩ := s.1.value hx
      exact ((l _ _ ec).value s.1 ey).trans (hB.value f ((k ..).mp ey))
    · exact iff_of_false (fun q => hx (((l _ _ ec) x).mp q).1)
        (fun q => hx ((mem_power U ..).mp ht _ q))
  · intro B hb C hc T eb ec
    refine ext U fun y => ?_
    by_cases hy : y ∈ Y
    · obtain ⟨x,_,e⟩ := s.2 y hy
      exact ((l _ _ eb).value s.1 e).symm.trans ((l _ _ ec).value s.1 e)
    · exact iff_of_false (fun q => hy ((mem_power U ..).mp hb _ q))
        (fun q => hy ((mem_power U ..).mp hc _ q))

theorem prod_transport (h : Equip X Y) : Equip (product X X) (product Y Y) := by
  obtain ⟨G,s,j⟩ := h
  obtain ⟨F,f,k⟩ := inverse U s j
  obtain ⟨g,rfl⟩ := onto U G
  let Q (V : Ultra A) (x y : Obj V) :=
    ∃ a b c d, x = opair a b ∧ y = opair c d ∧ Edge (obj V g) a c ∧ Edge (obj V g) b d
  have l (x y : Name A) : Local (fun V => Q V (obj V x) (obj V y)) := by
    unfold Q
    open SectionName in
      exact Local.ex fun a => Local.ex fun b => Local.ex fun c => Local.ex fun d =>
        ((raw x).equal ((raw a).ordered (raw b))).and
          (((raw y).equal ((raw c).ordered (raw d))).and
            (((raw g).edge (raw a) (raw c)).and ((raw g).edge (raw b) (raw d))))
  obtain ⟨H,sh,e⟩ := Local.relation (Q := Q) l U (product X X) (product Y Y)
  have a : Arr H (product X X) (product Y Y) := by
    refine ⟨sh,fun z hz => ?_⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := (prod_iff U ..).mp hz
    obtain ⟨w,hw,ew⟩ := s.1.value hu
    obtain ⟨t,ht,et⟩ := s.1.value hv
    have m := (pair_iff U ..).mpr ⟨hw,ht⟩
    refine ⟨_,⟨m,(e ..).mpr ⟨hz,m,_,_,_,_,rfl,rfl,ew,et⟩⟩,fun y hy => ?_⟩
    obtain ⟨a,b,c,d,q,rfl,ec,ed⟩ := ((e ..).mp hy.2).2.2
    obtain ⟨rfl,rfl⟩ := (opair_eq U).mp q
    rw [s.1.unique ec ew,s.1.unique ed et]
  refine ⟨H,⟨a,?_⟩,a,?_⟩
  · intro z hz
    obtain ⟨c,hc,d,hd,rfl⟩ := (prod_iff U ..).mp hz
    obtain ⟨u,hu,eu⟩ := s.2 c hc
    obtain ⟨v,hv,ev⟩ := s.2 d hd
    have m := (pair_iff U ..).mpr ⟨hu,hv⟩
    exact ⟨_,m,(e ..).mpr ⟨m,hz,_,_,_,_,rfl,rfl,eu,ev⟩⟩
  · intro x _ y _ z ex ey
    obtain ⟨a,b,c,d,rfl,rfl,ea,eb⟩ := ((e ..).mp ex).2.2
    obtain ⟨u,v,w,t,rfl,q,eu,ev⟩ := ((e ..).mp ey).2.2
    obtain ⟨rfl,rfl⟩ := (opair_eq U).mp q
    rw [f.unique ((k ..).mp ea) ((k ..).mp eu),f.unique ((k ..).mp eb) ((k ..).mp ev)]

def Quad {V : Ultra A} (D : Obj V) := product (product D D) (product D D)

theorem quadruples (U : Ultra A) : Equip (Quad (card U lam)) (card U lam) := by
  have e : #(lam.ord.ToType × lam.ord.ToType) = #lam.ord.ToType := by
    rw [mk_prod,lift_id,mk_ord_toType,mul_eq_self uncountable_lam.le]
  obtain ⟨f⟩ := Cardinal.eq.mp e
  have h : Equip (product (card U lam) (card U lam)) (card U lam) := by
    rw [card,ordinal,prod_obj]
    exact zip_equiv U ((ordinal_list _).crossed (ordinal_list _)) ((ordinal_list _).relabel f)
  exact equip_trans U (prod_transport h) h

theorem records_size (h : Arithmetic U) :
    Equip (card U theta) (power (Quad (card U lam))) :=
  equip_trans U h.2.2.2 (equip_symm U (power_transport (quadruples U)))
end IU.Model1636.Extension
