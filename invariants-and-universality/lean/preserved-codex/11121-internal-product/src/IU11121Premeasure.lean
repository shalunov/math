import IU11121LocalField
/-! Finite-field laws, stated on the original cut carrier. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

theorem score_cut (h : Score V j x e t) : Cut V.toSets t := by
  obtain ⟨_,_,_,fin,_,_,s,w⟩ := h
  exact weight_cut (space_pos fin.2 s) w

theorem norm (sp : Space V j x) (l : Ledger V j x c f) :
    V.app f V.empty = V.empty ∧ UnitOne V.toSets (V.app f x) := by
  obtain ⟨d,s⟩ := V.map_space V.empty V.two
  have fin := finite_zero V j
  have pos := space_pos fin.2 s
  have em : Table V V.empty V.empty V.empty := fun i =>
    iff_of_false (V.laws.empty_spec _) fun ⟨_,_,m,_⟩ => V.laws.empty_spec _ m
  have w := value sp l (local_empty V j x).1 fin
    (fun _ _ _ _ _ => iff_of_false (V.laws.empty_spec _) (V.laws.empty_spec _)) em s
  rw [number_zero] at w
  exact ⟨weight_zero pos w,weight_unit pos
    (value sp l (fun _ h => h) fin (controls_space V x _) (full_table sp fin.1 s) s)⟩

theorem score_mono (sp : Space V j x) (l : Ledger V j x c f)
    (ha : V.mem a c) (hd : V.mem d c) (sub : V.sub a d) :
    V.sub (V.app f a) (V.app f d) := by
  have h := (l.1 _).mp ha
  have g := (l.1 _).mp hd
  obtain ⟨u,fin,ca,cd⟩ := simultaneous h g
  obtain ⟨p,tp⟩ := tabulate V u a
  obtain ⟨q,tq⟩ := tabulate V u d
  obtain ⟨s,su⟩ := V.map_space u V.two
  have le := (number_le (table_small fin.2 tp) (table_small fin.2 tq)).mp
    (sub_bound (table_mono tp tq sub))
  exact weight_mono le (space_pos fin.2 su) (value sp l h.1 fin ca tp su) (value sp l g.1 fin cd tq su)

theorem score_add (sp : Space V j x) (l : Ledger V j x c f)
    (ha : V.mem a c) (hd : V.mem d c) (dis : Disjoint V.toSets a d) (un : UnionOf V.toSets a d t) :
    Add V.toSets (V.app f a) (V.app f d) (V.app f t) := by
  have h := (l.1 _).mp ha
  have g := (l.1 _).mp hd
  obtain ⟨u,fin,ca,cd⟩ := simultaneous h g
  obtain ⟨p,tp⟩ := tabulate V u a
  obtain ⟨q,tq⟩ := tabulate V u d
  obtain ⟨r,tr⟩ := tabulate V u t
  obtain ⟨s,su⟩ := V.map_space u V.two
  have w := value sp l (union_sub (V := V) h.1 g.1 un) fin (union_control ca cd un) tr su
  rw [sum_count (table_small fin.2 tp) (table_small fin.2 tq)
    (table_disjoint sp fin.1 h.1 g.1 cd tp tq dis) (table_union tp tq tr un)] at w
  exact weight_add (space_pos fin.2 su) (value sp l h.1 fin ca tp su) (value sp l g.1 fin cd tq su) w

theorem score_continuous (sp : Space V j x) (l : Ledger V j x c f)
    (m : V.Map p V.omega c) (inc : Inc V.toSets p) (all : UnionSeq V.toSets p a)
    (ha : V.mem a c) (q : V.obj) :
    V.mem q (V.app f a) ↔ ∃ n, V.mem n V.omega ∧ V.mem q (V.app f (V.app p n)) := by
  obtain ⟨i,hi,eq⟩ := stabilizes sp ((l.1 _).mp ha) m
    (fun n hn => (l.1 _).mp (m.2 n hn).1) inc all
  constructor
  · exact fun h => ⟨i,hi,by rwa [eq i hi (fun _ y => y)]⟩
  · rintro ⟨n,hn,h⟩
    exact score_mono sp l (m.2 n hn).1 ha (fun r hr => (all r).mpr ⟨_,hn,hr⟩) _ h

theorem cylinder_value (sp : Space V j x) (l : Ledger V j x c f)
    (fin : FiniteSubset V.toSets u j) (m : V.Map a u V.two)
    (z : Cylinder V.toSets x u a e) (su : Space V u d) :
    V.mem e c ∧ Weight 1 (number V d) (V.app f e) ∧ V.app f e ≠ V.empty := by
  have ax := raw_sub (V := V) ⟨u,a,fin,m,z⟩
  have dep := raw_controls sp fin.1 z
  have w := value sp l ax fin dep (single_table sp fin.1 m z) su
  rw [singleton_count] at w
  exact ⟨(l.1 _).mpr ⟨ax,u,fin,dep⟩,w,weight_pos N.one_pos (space_pos fin.2 su) w⟩

theorem uniform (sp : Space V j x) (l : Ledger V j x c f)
    (fin : FiniteSubset V.toSets u j) (m : V.Map a u V.two) (n : V.Map d u V.two)
    (z : Cylinder V.toSets x u a e) (g : Cylinder V.toSets x u d t) :
    V.app f e = V.app f t := by
  obtain ⟨s,su⟩ := V.map_space u V.two
  exact weight_unique (cylinder_value sp l fin m z su).2.1 (cylinder_value sp l fin n g su).2.1

end
end IU11121.ProductSpace

