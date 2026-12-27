import IU13BWSource

/-! A single ground critical point closes the specified new function
and admits arbitrarily high ground embeddings with the required
predicate agreement in the actual extension. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}
open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

theorem simultaneous (h : Woodin M δ) (small : Small M δ A.carrier)
    (β : M.obj) (hd : M.mem β δ) {K : (extension A g).obj}
    (w : levels (extension A g) (check A g δ) K)
    (F : (extension A g).obj)
    (fm : (extension A g).Map F (check A g δ) (check A g δ))
    (sub : (extension A g).sub Y ((extension A g).app K (check A g δ))) :
    ∃ b f D R T V B κ,
      M.mem b δ ∧ M.Map f A.carrier b ∧ M.InjOn f A.carrier ∧
      LabelOrder A b f D R ∧ LabelFilter A g f T ∧ levels M δ V ∧
      M.sub B (M.app V δ) ∧ M.mem κ δ ∧ M.Card κ ∧ M.mem M.omega κ ∧
      M.mem b κ ∧ M.mem β κ ∧ Small M κ A.carrier ∧ StrongBelow M δ B κ ∧
      closedUnder (extension A g) F (check A g κ) ∧
      (∀ y, (extension A g).mem y Y ↔ Decode (extension A g) T
        (check A g V) (check A g B) (check A g δ) y) ∧
      ReflectionAt A g T Y K V B δ D R κ := by
  obtain ⟨τ,rfl⟩ := as_name g F
  obtain ⟨_,C,_,c,l,r⟩ := Dom.name_club A h.1 small τ hd
  obtain ⟨b,bd,f,m,inj⟩ := small
  obtain ⟨D,R,d⟩ := label_order A m
  obtain ⟨T,tf⟩ := label_filter A g m
  obtain ⟨V,v⟩ := levels.exists_of_ordinal h.1.1.1
  obtain ⟨U,p⟩ := pull A g (M.app V δ) T Y
  obtain ⟨B,rows,names⟩ := name_rows A g m inj tf (M.app V δ) U
  have s := rows_top v ⟨h.1.1,.inr h.1.2.1⟩ bd rows
  obtain ⟨κ,k,card,om,bk,kc,z⟩ := h.on_club v s c bd
  obtain ⟨bk',sm,_⟩ := l κ kc
  have cl := ((r G g).2.2.2 fm).2 (check A g κ) ((old_iff A g _ _).mpr kc)
  have up := up_to A g tf m d h.1 v ⟨card,.inr om⟩ k bk z names
  refine ⟨b,f,D,R,T,V,B,κ,bd,m,inj,d,tf,v,s,k,card,om,bk,bk',sm,z,cl,?_,?_⟩
  · exact source_decode A g h.1 v m inj bd tf w sub
      (fun x hx => (p x hx).symm.trans (names x hx))
  · exact reflect_all A g h.1 v m inj bd tf w k up p

end IU13B1.SmallNames
