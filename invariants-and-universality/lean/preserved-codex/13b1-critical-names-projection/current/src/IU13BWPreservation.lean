import IU13BWLower

/-! Simultaneous critical point, closure and actual predicate agreement
for an arbitrary new function and an arbitrary new predicate. This is
the atomic fragment. The full generated formula algebra is stronger. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}


theorem predicate_lifts (h : Woodin M δ) (s : Small M δ A.carrier)
    (β : M.obj) (hd : M.mem β δ) :
    let E := extension A g
    Inaccessible E (check A g δ) ∧
    ∃ K, levels E (check A g δ) K ∧
    ∀ F, E.Map F (check A g δ) (check A g δ) →
    ∀ Y, E.sub Y (E.app K (check A g δ)) →
    ∃ b f D R T V B κ, M.mem b δ ∧ M.Map f A.carrier b ∧ M.InjOn f A.carrier ∧
      LabelOrder A b f D R ∧ LabelFilter A g f T ∧ levels M δ V ∧
      M.sub B (M.app V δ) ∧ M.mem κ δ ∧ M.mem β κ ∧ M.mem b κ ∧
      Small M κ A.carrier ∧ StrongBelow M δ B κ ∧ Inaccessible M κ ∧
      Inaccessible E (check A g κ) ∧ closedUnder E F (check A g κ) ∧
      E.Val T (check A g B) Y ∧ Agreement A g T Y K V B δ D R κ := by
  intro E
  have id := inaccessible_upward A g h.1 s
  obtain ⟨K,w⟩ := levels.exists_of_ordinal id.1.1
  refine ⟨id,K,w,?_⟩
  intro F fm Y sub
  obtain ⟨τ,rfl⟩ := as_name g F
  obtain ⟨_,I,_,c,l,r⟩ := Dom.name_club A h.1 s τ hd
  obtain ⟨b,bd,f,m,inj⟩ := s
  obtain ⟨D,R,d⟩ := label_order A m
  obtain ⟨Q,C,rfl,rfl⟩ := trace_present A d inj
  have wg := trace_generic A g C m inj d
  obtain ⟨T,tf⟩ := label_filter A g m
  obtain ⟨V,v⟩ := levels.exists_of_ordinal h.1.1.1
  have cov : Covers E T (check A g (M.app V δ)) Y := by
    intro y hy
    obtain ⟨a,ha,ya⟩ := earlier (E := E) (k := check A g δ) (F := K) (y := y) ⟨id.1,.inr id.2.1⟩ w (sub y hy)
    obtain ⟨u,hu,k⟩ := bounded_names A g h.1 v m inj bd tf w a ha
    obtain ⟨x,mx,vx⟩ := k y ya
    exact ⟨x,sub_image (base A g) (v.mono h.1.1.1 (at_top _ _) hu) x mx,vx⟩
  obtain ⟨L,_,raw⟩ := name_value A g m inj tf _ cov
  obtain ⟨B,st,vy,names⟩ := stable_name A g C wg (traced A g tf)
    (v.trans h.1.1.1 (at_top _ _)) cov raw
  have rows : Rows M (M.app V δ) b B := by
    intro t ht
    obtain ⟨x,i,hx,hi,k⟩ := st.1 _ ht
    exact ⟨_,_,hx,d.2.1 _ hi,k⟩
  have p := rows_top v ⟨h.1.1,.inr h.1.2.1⟩ bd rows
  obtain ⟨κ,k,card,om,bk,kc,z⟩ := h.on_club v p c bd
  obtain ⟨bk',sm,_⟩ := l κ kc
  have cl := ((r G g).2.2.2 fm).2 (check A g κ) ((old_iff A g _ _).mpr kc)
  obtain ⟨U,u⟩ := pull A g (M.app V δ) T Y
  have up := up_to A g tf m d h.1 v ⟨card,.inr om⟩ k bk z
    (fun x hx => (u _ hx).trans (names _ hx))
  have ik := z.critical h.1 v card om k
  obtain ⟨S,t,ms,_⟩ := two_in (V := M) (a := B) (b := B)
  have val := (val_iff (trans_image (base A g) t) (((base A g).mem B S).mpr ms)).mpr vy
  exact ⟨b,f,_,_,T,V,B,κ,bd,m,inj,d,tf,v,p,k,bk',bk,sm,z,ik,inaccessible_upward A g ik sm,
    cl,val,lower A g C h.1 v m inj bd tf d w ik k bk st vy up u⟩

end IU13B1.SmallNames
