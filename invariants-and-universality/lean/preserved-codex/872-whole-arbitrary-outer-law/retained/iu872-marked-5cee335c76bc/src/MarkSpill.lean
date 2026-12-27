import MatchReadback


namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {G F D q L b f g W i : V}
set_option maxHeartbeats 5000000
open ArrayData

/-- Each requested mark is a representative on the original domain, with
the same input and output graphs as the simultaneous class reading. -/
theorem mark_representative (d : h.Degrees D q L)
    (read : h.SingleReading D q L b f g W F) (hi : M.E i M.N) :
    ∃ R, h.Representative D q L b f g W R ∧
      ∀ x y, M.App R x y → ∃ t, M.App F x t ∧ RowBits h t i y := by
  obtain ⟨R,reg,coord⟩ := h.read_coordinate read.regular hi
  refine ⟨R,⟨read.base,read.input,read.joins,read.output,read.diffuse,reg,?_⟩,coord⟩
  intro x y xy
  obtain ⟨t,xt,ty⟩ := coord x y xy
  obtain ⟨u,v,xu,uv,miss,w,fw,rows,list⟩ := read.exact_list _ _ xt
  have hy := (h.app_mem reg.ff xy).2
  have yv : M.E y v := by
    obtain ⟨a,ha,ia,_⟩ := fw.2 _ hi
    have eq := h.row_bits_eq hy ha ty (rows i hi _ ia) hi
    exact (list y).mpr ⟨i,eq.symm ▸ ia⟩
  obtain ⟨z,_,zv⟩ := d.cover.2 _ (h.app_mem read.output uv).2
  have same := (((d.classes _ _).mp zv).2 y).mp yv
  obtain ⟨a,_,ya,_⟩ := d.cover.1.2 _ hy
  have va := (d.kernel _ _ _ _ zv ya).mpr same.2
  exact ⟨u,v,xu,uv,va.symm ▸ ya,miss⟩

end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop}
set_option maxHeartbeats 5000000

/-- A single native open exception at price k covers the prefix collisions
with every alternative on a fixed internal roster. The assigned lengths
form a single internal graph, also for nonstandard row indices. -/
theorem mark_spill (z : ZFAD E) {G : V} (g : z.ops.IsFun G z.ops.N z.model.tape)
    {R : V} (s : z.model.Spread R) {k : V} (hk : E k z.ops.N) :
    ∃ lengths O, z.ops.IsFun lengths z.ops.N z.ops.N ∧ z.model.PrefixCap k z.model.tape O ∧
      ∀ i t n x y, z.ops.App G i t → z.ops.App lengths i n → z.ops.App R x y →
        z.ops.Same n y t → E x O := by
  let h := z.model
  let M := z.ops
  let hit := fun i n O => ∀ t x y, M.App G i t → M.App R x y → M.Same n y t → M.E x O
  let allow := fun i O => ∃ n, M.E n M.N ∧ hit i n O
  obtain ⟨O,co,cover⟩ := z.prefix_spill hk allow
    (by unfold allow hit Ops.Same; zf_form) (by
      intro i j hi ij
      obtain ⟨l,hl,_,un⟩ := h.add_total hk hi
      obtain rfl := un j ij
      obtain ⟨t,ht,_,uniq⟩ := g.2 _ hi
      obtain ⟨n,hn,small⟩ := s _ (h.ind.2 _ hl)
      obtain ⟨U,cu,bound⟩ := small _ ht
      refine ⟨U,cu,n,hn,?_⟩
      intro v x y iv xy eq
      obtain rfl := uniq _ iv
      exact bound _ _ xy eq)
  obtain ⟨lengths,ff,length⟩ := h.least_map M.N (fun i n => hit i n O)
    (by unfold hit Ops.Same; zf_form) (by
      intro i hi
      obtain ⟨U,sub,n,hn,c⟩ := cover i hi
      exact ⟨n,hn,fun t x y it xy a => sub x (c t x y it xy a)⟩)
  exact ⟨lengths,O,ff,co,fun i t n x y it e => (length i n e).1 t x y it⟩


open Ops.Model.ArrayData

/-- All coordinate/target pairs share one open exception. The coordinate
graphs themselves need only exist one at a time. The resulting length graph
is indexed by the original pairing table and uses no choice of a graph bank. -/
theorem mark_spill_grid (z : ZFAD E) {G F D q L b f g W : V}
    (d : z.model.Degrees D q L) (read : z.model.SingleReading D q L b f g W F)
    (targets : z.ops.IsFun G z.ops.N z.model.tape)
    {k : V} (hk : E k z.ops.N) :
    ∃ lengths O, z.ops.IsFun lengths z.ops.N z.ops.N ∧ z.model.PrefixCap k z.model.tape O ∧
      ∀ i j p n v x t y, E i z.ops.N → z.ops.Enc z.model.pairTable i j p → z.ops.App lengths p n →
        z.ops.App G j v → z.ops.App F x t → E y z.model.tape → RowBits z.model t i y →
        z.ops.Same n y v → E x O := by
  let h := z.model
  let M := z.ops
  let hit := fun p n O => ∀ i j v x t y, M.Enc h.pairTable i j p → M.App G j v →
    M.App F x t → M.E y h.tape → RowBits h t i y → M.Same n y v → M.E x O
  let allow := fun p O => ∃ n, M.E n M.N ∧ hit p n O
  obtain ⟨O,co,cover⟩ := z.prefix_spill hk allow
    (by unfold allow hit RowBits Ops.Enc Ops.Same; zf_form) (by
      intro p l hp pl
      obtain ⟨l',hl,_,un⟩ := h.add_total hk hp
      obtain rfl := un l pl
      obtain ⟨i,j,e,unique⟩ := h.unpair_total hp
      obtain ⟨hi,hj,_⟩ := (h.pairTable_spec _ _ _).mp e
      obtain ⟨R,rep,rr⟩ := h.mark_representative d read hi
      have s := h.diffuse_spread (h.representative_map d rep)
      have coord (x t y) (xt : M.App F x t) (hy : M.E y h.tape) (row : RowBits h t i y) :
          M.App R x y := by
        obtain ⟨a,ha,xa,_⟩ := rep.regular.ff.2 _ (h.app_mem read.regular.ff xt).1
        obtain ⟨t',xt',ta⟩ := rr _ _ xa
        obtain rfl := h.app_unique read.regular.ff xt xt'
        exact h.row_bits_eq ha hy ta row hi ▸ xa
      obtain ⟨v,hv,_,uniq⟩ := targets.2 _ hj
      obtain ⟨n,hn,small⟩ := s _ (h.ind.2 _ hl)
      obtain ⟨U,cu,bound⟩ := small _ hv
      refine ⟨U,cu,n,hn,?_⟩
      intro a b u x t y ab bu xt hy row eq
      obtain ⟨rfl,rfl⟩ := unique a b ab
      obtain rfl := uniq _ bu
      exact bound _ _ (coord x t y xt hy row) eq)
  obtain ⟨lengths,ff,length⟩ := h.least_map M.N (fun p n => hit p n O)
    (by unfold hit RowBits Ops.Enc Ops.Same; zf_form) (by
      intro p hp
      obtain ⟨U,sub,n,hn,c⟩ := cover p hp
      exact ⟨n,hn,fun i j v x t y e jv xt hy b a => sub x (c i j v x t y e jv xt hy b a)⟩)
  exact ⟨lengths,O,ff,co,fun i j p n v x t y _ e pn => (length p n pn).1 i j v x t y e⟩

end IU872.ZF.ZFAD
