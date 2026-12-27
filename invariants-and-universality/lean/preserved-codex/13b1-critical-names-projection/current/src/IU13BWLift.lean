import IU13BWEmbedding
import IU13BWLimit

/-! The relation is a genuine internal injection preserving and reflecting
membership. Elementarity for arbitrary formulas is a distinct obligation. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}
open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

def LiftAt (A : Presentation P) {G : Set M.obj} (g : Generic P G)
    (T Y K : (extension A g).obj) (V B δ D R κ : M.obj) :=
  let E := extension A g
  ∀ a, E.mem a (check A g δ) → ∀ θ, M.Ordinal θ → M.mem δ θ →
    ∃ t H N j X Z J, M.Ordinal t ∧ M.mem θ t ∧ levels M t H ∧ M.isTrans N ∧
      Elementary M (M.app H t) N j ∧ M.mem D (M.app H t) ∧ M.app j D = D ∧
      M.mem R (M.app H t) ∧ M.app j R = R ∧ M.mem V (M.app H t) ∧ M.mem B (M.app H t) ∧
      (∀ x, M.mem x (M.app V κ) → M.app j x = x) ∧
      Paired A g T (M.app H t) N j X Z J ∧ AtomicMap E X Z J ∧
      E.app J (check A g κ) = check A g (M.app j κ) ∧
      (∀ x, E.mem x (check A g κ) → E.app J x = x) ∧
      E.mem a (check A g (M.app j κ)) ∧ E.sub (E.app K a) Z ∧
      CorrectAt A g T Y (E.app K a) (M.app j V) (M.app j B) (M.app j δ)

theorem lift_at (m : M.Map f A.carrier b) (inj : M.InjOn f A.carrier)
    (ko : M.Ordinal κ) (bk : M.mem b κ) (d : LabelOrder A b f D R) (tf : LabelFilter A g f T)
    {K : (extension A g).obj} (u : ReflectionAt A g T Y K V B δ D R κ) :
    LiftAt A g T Y K V B δ D R κ := by
  obtain ⟨Q,C,rfl,rfl⟩ := trace_present A d inj
  have wg := trace_generic A g C m inj d
  intro a ha θ o k
  obtain ⟨w,L,l,p⟩ := labels_total M C.carrier κ
  obtain ⟨t,ot,ht,r,lim,high⟩ := limit_height o k L
  obtain ⟨H,N,j,h,n,e,_,fix,move,cv,low,md,fd,mr,fr,mv,mb,dec⟩ := u _ ha _ ot r
  have tx := h.trans ot (at_top _ _)
  obtain ⟨X,Z,J,v⟩ := pair_names A g tx n e.1 T
  obtain ⟨cp,below⟩ := critical_pairs A g d tf tx n e md fd l (high _ h) p fix v
  have fixed (p) (hp : Q.valid p) : M.app j p = p :=
    fix p (ko.1 _ bk _ (d.2.1 _ ((C.valid _).mpr hp)))
  have u := paired_embedding A g C wg ot lim h n e md mr fr fixed (traced A g tf) v
  refine ⟨t,H,N,j,X,Z,J,ot,ht,h,n,e,md,fd,mr,fr,mv,mb,low,v,u,map_at u.1 cp,
    fun _ h => map_at u.1 (below _ h),move,?_,dec⟩
  exact fun x hx => (v.2.2.2.1 x).mpr (cv x hx)

theorem atomic_lifts (h : Woodin M δ) (s : Small M δ A.carrier)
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
      LiftAt A g T Y K V B δ D R κ := by
  intro E
  have id := inaccessible_upward A g h.1 s
  obtain ⟨K,w⟩ := levels.exists_of_ordinal id.1.1
  refine ⟨id,K,w,?_⟩
  intro F m Y sub
  obtain ⟨b,f,D,R,T,V,B,κ,d,r,inj,o,t,v,p,k,c,om,bk,z,sm,q,cl,dec,ref⟩ :=
    simultaneous A g h s β hd w F m sub
  have ik := q.critical h.1 v c om k
  exact ⟨b,f,D,R,T,V,B,κ,d,r,inj,o,t,v,p,k,z,bk,sm,q,ik,inaccessible_upward A g ik sm,
    cl,dec,lift_at A g r inj ik.1.1 bk o t ref⟩

end IU13B1.SmallNames
