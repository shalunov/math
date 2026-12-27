import IU13BWLowFixed

/-! A statement wholly in terms of the internal objects of the final
extension, with both large-cardinal calculations on the same forcing. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}


def AtomicAgreement (E : ZFCModel.{0}) (δ : E.obj) :=
  ∀ β, E.mem β δ → ∃ K, levels E δ K ∧ ∀ F, E.Map F δ δ →
    ∀ Y, E.sub Y (E.app K δ) → ∃ κ, E.mem κ δ ∧ E.mem β κ ∧ Inaccessible E κ ∧
      closedUnder E F κ ∧ ∀ a, E.mem a δ →
        ∃ X Z J, E.isTrans X ∧ E.isTrans Z ∧ AtomicMap E X Z J ∧
          E.mem Y X ∧ E.mem κ X ∧ E.sub (E.app K δ) X ∧
          (∀ x, E.mem x (E.app K κ) → E.app J x = x) ∧ E.mem a (E.app J κ) ∧
          E.sub (E.app K a) Z ∧ ∀ x, E.mem x (E.app K a) → (E.mem x Y ↔ E.mem x (E.app J Y))

theorem atomic_agreement (h : Woodin M δ) (s : Small M δ A.carrier) :
    AtomicAgreement (extension A g) (check A g δ) := by
  let i := base A g
  intro β hb
  obtain ⟨d,hd,rfl⟩ := (i.members _ _).mp hb
  obtain ⟨_,K,k,all⟩ := predicate_lifts A g h s d hd
  refine ⟨_,k,?_⟩
  intro F m Y sub
  obtain ⟨b,f,D,R,T,V,B,κ,bd,ff,inj,_,tf,v,_,kd,dk,bk,_,_,ik,ik',cl,_,r⟩ :=
    all F m Y sub
  have cv := full_level A g h.1 v ff inj bd tf k
  have low := fixed_cover A g v h.1 k ik kd ff inj bk tf
  refine ⟨_,(i.mem _ _).mpr kd,(i.mem _ _).mpr dk,ik',cl,?_⟩
  intro a ha
  obtain ⟨t,H,N,j,X,Z,J,o,_,u,n,e,_,_,_,_,mv,_,fix,p,em,my,mk,_,_,move,c,read⟩ :=
    r a ha _ (next_ordinal h.1.1.1) (at_top _ _)
  have t' := u.trans o (at_top _ _)
  obtain ⟨_,vm⟩ := v.1
  have stay (x) (hx : M.mem x (M.succ δ)) :=
    t' _ (Emb.edge_mem t' mv (vm.2 _ hx).2)
  refine ⟨X,Z,J,p.1,p.2.1,em,my,mk,?_,
    fixed_rank A g t' n e (stay _ (below_top kd)) fix p em low,move,c,read⟩
  intro x hx
  obtain ⟨y,hy,z⟩ := cv x hx
  exact (p.2.2.1 _).mpr ⟨y,sub_image i (stay _ (at_top _ _)) y hy,z⟩

theorem small_extension {k : M.obj} (h : Woodin M δ) (lt : M.mem δ k)
    (hk : Measurable M k) (s : Small M δ A.carrier) :
    let E := extension A g
    Inaccessible E (check A g δ) ∧ AtomicAgreement E (check A g δ) ∧
      E.mem (check A g δ) (check A g k) ∧ Measurable E (check A g k) := by
  obtain ⟨a,b',c⟩ := both_small A g h.1 lt hk s
  exact ⟨a,atomic_agreement A g h s,b',c⟩

theorem iteration_extension {k D' T' B' : M.obj} (h : Woodin M δ) (lt : M.mem δ k)
    (hk : Measurable M k) (it : Iteration M A.carrier A.edges T' D')
    (sm : Small M δ B')
    (codes : ∀ r x v, M.atPair T' r (M.ordered x v) → M.mem v B') :
    let E := extension A g
    Inaccessible E (check A g δ) ∧ AtomicAgreement E (check A g δ) ∧
      E.mem (check A g δ) (check A g k) ∧ Measurable E (check A g k) :=
  small_extension A g h lt hk (alphabet_bound A h.1 it sm codes)

end IU13B1.SmallNames
