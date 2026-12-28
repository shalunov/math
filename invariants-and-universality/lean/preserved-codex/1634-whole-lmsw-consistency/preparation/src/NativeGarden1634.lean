import NativeBand1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

variable {G : Set V.obj} {o F x j y : V.obj}

/-- Each row has cofinally many points of every colour. The intersections
are countable as computed by the structure itself. -/
structure Rows (V : ZFCModel.{0}) (T R S : V.obj) : Prop where
  keys : ∀ i x, V.atPair R i x → V.mem i T ∧ V.mem x V.omegaTwo
  unique : ∀ z x y, V.mem z V.omegaTwo → V.mem x V.omegaTwo → V.mem y V.omegaTwo →
    V.atPair S z x → V.atPair S z y → x = y
  high : ∀ i x B, V.mem i T → V.mem x V.omegaTwo → V.mem B V.omegaTwo → Along V R S i x B
  apart : ∀ i j, V.mem i T → V.mem j T → i ≠ j → ∃ Z, V.AtMost Z V.omega ∧
    ∀ z, V.atPair R i z → V.atPair R j z → V.mem z Z

theorem quot_rows (g : Generic (block v) G) (h : o ∈ G)
    (z : (carrier D.ground_codes.locks g o).ZFC) :
    ∃ R S, Rows (model _ _ _ z) (inc g o v.c) R S := by
  let c := D.ground_codes.locks
  let E := model c g o z
  obtain ⟨R,k,e⟩ := generic_band (D:=D) g h z
  obtain ⟨S,j,s⟩ := slots V
  refine ⟨R,inc g o S,k,?_,?_,?_⟩
  · intro u x y hu hx hy f l
    obtain ⟨_,_,rfl⟩ := (inc_members g h V.omegaTwo _).mp hu
    obtain ⟨_,_,rfl⟩ := (inc_members g h V.omegaTwo _).mp hx
    obtain ⟨_,_,rfl⟩ := (inc_members g h V.omegaTwo _).mp hy
    exact congrArg _ (j _ _ _ ((inc_entry c g h _ _ _).mp f) ((inc_entry c g h _ _ _).mp l))
  · intro i x B hi0 hx0 hb0
    obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hi0
    obtain ⟨x,hx,rfl⟩ := (inc_members g h V.omegaTwo _).mp hx0
    obtain ⟨B,hb,rfl⟩ := (inc_members g h V.omegaTwo _).mp hb0
    obtain ⟨u,hu,n,t,b⟩ := stamp_high g hi (s _ hx) hb
    exact ⟨inc g o u,(inc_mem c g h _ _).mpr hu,fun w => n ((inc_mem c g h _ _).mp w),
      (inc_entry c g h _ _ _).mpr t,(e _ _ hi hu).mpr b⟩
  intro i y hi0 hy0 ne
  obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hi0
  obtain ⟨y,hy,rfl⟩ := (inc_members g h _ _).mp hy0
  obtain ⟨Z,m,t⟩ := intersection g hi hy (fun r => ne (congrArg _ r))
  refine ⟨inc g o Z,bound_inc c g h m,?_⟩
  intro q a b
  obtain ⟨q,hq,rfl⟩ := (inc_members g h V.omegaTwo _).mp (k _ _ a).2
  exact (inc_mem c g h _ _).mpr (t _ hq ((e _ _ hi hq).mp a) ((e _ _ hy hq).mp b))

theorem count_second (v : Scale V) : V.CountablePower V.omegaTwo := by
  obtain ⟨F,f⟩ := V.map_space V.omega V.omegaTwo
  refine ⟨F,f,antisymm ?_ (V.constants f)⟩
  obtain ⟨T,d⟩ := V.cartesian V.omega V.omegaTwo
  have i := inf_two V
  have l := product_low d i (sub_bound (inf_sub i)) (V.refl_bound _)
  apply small_sets (inf_one V) (IU16410.ZFCModel.trans l (sym_bound v.second)) _ i
    (IU16410.small_of_equinum v.second)
  intro t ht
  have m := (f _).mp ht
  refine ⟨?_,IU16410.ZFCModel.trans (graph_size m) (sub_bound (inf_sub (inf_one V)))⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := m.1 _ hz
  exact (d _).mpr ⟨_,_,hi,(m.2 _ hi).1,rfl⟩
end Lock
end
end IU1634.Native
