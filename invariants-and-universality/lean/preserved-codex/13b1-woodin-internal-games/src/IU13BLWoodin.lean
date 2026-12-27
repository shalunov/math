import IU13BLStrength

/-! Small forcing preserves the internal strong-for-subsets definition
of Woodin at the identical ordinal. All predicates and heights here
range over the extension. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

open IU13B1.Large.Emb.Eval IU13B1.Large.Lift
variable {T U Y Z K : (extension A g).obj}

theorem woodin_upward (h : Woodin M δ) (s : Small M δ A.carrier) :
    Woodin (extension A g) (check A g δ) := by
  let E := extension A g
  have id := inaccessible_upward A g h.1 s
  obtain ⟨K,w⟩ := levels.exists_of_ordinal id.1.1
  refine ⟨id,K,w,?_⟩
  intro Y sub
  obtain ⟨b,bd,f,m,inj⟩ := s
  obtain ⟨D,R,d⟩ := label_order A m
  obtain ⟨Q,C,rfl,rfl⟩ := trace_present A d inj
  have wg := trace_generic A g C m inj d
  obtain ⟨T,tf⟩ := label_filter A g m
  obtain ⟨V,v⟩ := levels.exists_of_ordinal h.1.1.1
  have all := full_level A g h.1 v m inj bd tf w
  have cov : Covers E T (check A g (M.app V δ)) Y := fun y hy => all y (sub _ hy)
  obtain ⟨L,_,raw⟩ := name_value A g m inj tf _ cov
  obtain ⟨B,st,vy,names⟩ := stable_name A g C wg (traced A g tf)
    (v.trans h.1.1.1 (at_top _ _)) cov raw
  have rows : Rows M (M.app V δ) b B := by
    intro t ht
    obtain ⟨x,i,hx,hi,k⟩ := st.1 _ ht
    exact ⟨_,_,hx,d.2.1 _ hi,k⟩
  have p := rows_top v ⟨h.1.1,.inr h.1.2.1⟩ bd rows
  obtain ⟨_,I,_,c,l,_⟩ := Dom.name_club A h.1 ⟨b,bd,f,m,inj⟩ B bd
  obtain ⟨κ,k,card,om,bk,kc,z⟩ := h.on_club v p c bd
  obtain ⟨_,sm,_⟩ := l κ kc
  obtain ⟨U,u⟩ := pull A g (M.app V δ) T Y
  have up := up_to A g tf m d h.1 v ⟨card,.inr om⟩ k bk z
    (fun x hx => (u _ hx).trans (names _ hx))
  have ik := z.critical h.1 v card om k
  have ik' := inaccessible_upward A g ik sm
  exact ⟨_,((base A g).mem _ _).mpr k,ik'.1,ik'.2.1,fun a _ ha =>
    strength A g C h.1 v m inj bd tf d w ik k bk st vy up u sub a ha⟩

theorem small_extension_full {k : M.obj} (h : Woodin M δ) (lt : M.mem δ k)
    (hk : Measurable M k) (s : Small M δ A.carrier) :
    let E := extension A g
    Woodin E (check A g δ) ∧ E.mem (check A g δ) (check A g k) ∧ Measurable E (check A g k) := by
  exact ⟨woodin_upward A g h s,(small_extension A g h lt hk s).2.2⟩

theorem iteration_extension_full {k D' T' B' : M.obj} (h : Woodin M δ) (lt : M.mem δ k)
    (hk : Measurable M k) (it : Iteration M A.carrier A.edges T' D')
    (sm : Small M δ B')
    (codes : ∀ r x v, M.atPair T' r (M.ordered x v) → M.mem v B') :
    let E := extension A g
    Woodin E (check A g δ) ∧ E.mem (check A g δ) (check A g k) ∧ Measurable E (check A g k) :=
  small_extension_full A g h lt hk (alphabet_bound A h.1 it sm codes)

end IU13B1.SmallNames
