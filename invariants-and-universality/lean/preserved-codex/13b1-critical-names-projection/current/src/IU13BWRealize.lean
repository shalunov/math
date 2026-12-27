import IU13BWInaccessible

/-! The candidate name relation, both transitive ranges and the
predicate decoder are sets of the same actual extension. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}
open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

def RealizedAt (A : Presentation P) {G : Set M.obj} (g : Generic P G)
    (T Y K : (extension A g).obj) (V B δ D R κ : M.obj) :=
  let E := extension A g
  ∀ a, E.mem a (check A g δ) → ∀ θ, M.Ordinal θ → M.mem δ θ →
    ∃ t H N j X Z J, M.Ordinal t ∧ M.mem θ t ∧ levels M t H ∧ M.isTrans N ∧
      Elementary M (M.app H t) N j ∧ M.mem D (M.app H t) ∧ M.app j D = D ∧
      M.mem R (M.app H t) ∧ M.app j R = R ∧ M.mem V (M.app H t) ∧ M.mem B (M.app H t) ∧
      (∀ x, M.mem x (M.app V κ) → M.app j x = x) ∧
      Paired A g T (M.app H t) N j X Z J ∧
      E.atPair J (check A g κ) (check A g (M.app j κ)) ∧
      (∀ x, E.mem x (check A g κ) → E.atPair J x x) ∧
      E.mem a (check A g (M.app j κ)) ∧ E.sub (E.app K a) Z ∧
      CorrectAt A g T Y (E.app K a) (M.app j V) (M.app j B) (M.app j δ)

theorem realize (d : LabelOrder A b f D R) (tf : LabelFilter A g f T)
    {K : (extension A g).obj} (u : ReflectionAt A g T Y K V B δ D R κ) :
    RealizedAt A g T Y K V B δ D R κ := by
  intro a ha θ o k
  obtain ⟨w,L,l,p⟩ := labels_total M D κ
  obtain ⟨t,ot,ht,r,high⟩ := sufficient_height o k L
  obtain ⟨H,N,j,h,n,e,_,fix,move,cv,low,md,fd,mr,fr,mv,mb,dec⟩ := u _ ha _ ot r
  have tx := h.trans ot (at_top _ _)
  obtain ⟨X,Z,J,v⟩ := pair_names A g tx n e.1 T
  obtain ⟨cp,below⟩ := critical_pairs A g d tf tx n e md fd l (high _ h) p fix v
  refine ⟨t,H,N,j,X,Z,J,ot,ht,h,n,e,md,fd,mr,fr,mv,mb,low,v,cp,below,move,?_,dec⟩
  exact fun x hx => (v.2.2.2.1 x).mpr (cv x hx)

theorem small_forcing (h : Woodin M δ) (s : Small M δ A.carrier)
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
      (∀ y, E.mem y Y ↔ Decode E T (check A g V) (check A g B) (check A g δ) y) ∧
      RealizedAt A g T Y K V B δ D R κ := by
  intro E
  have id := inaccessible_upward A g h.1 s
  obtain ⟨K,w⟩ := levels.exists_of_ordinal id.1.1
  refine ⟨id,K,w,?_⟩
  intro F m Y sub
  obtain ⟨b,f,D,R,T,V,B,κ,d,r,inj,o,t,v,p,k,c,om,bk,z,sm,q,cl,dec,ref⟩ :=
    simultaneous A g h s β hd w F m sub
  have ik := q.critical h.1 v c om k
  exact ⟨b,f,D,R,T,V,B,κ,d,r,inj,o,t,v,p,k,z,bk,sm,q,ik,inaccessible_upward A g ik sm,
    cl,dec,realize A g o t ref⟩

end IU13B1.SmallNames
