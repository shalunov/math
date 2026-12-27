import FiniteSubsets16410
import VectorGraphs16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.Vec
open ZFCModel Modulus
universe u
variable {M : ZFCModel.{u}} {P : Modulus M} {A : M.obj}

def Closed (P : Modulus M) (A S : M.obj) :=
  M.mem (0 : Vec P A).code S ∧
  (∀ x y : Vec P A, M.mem x.code S → M.mem y.code S → M.mem (x+y).code S) ∧
  ∀ x : Vec P A, M.mem x.code S → M.mem (-x).code S

theorem defClosed {X : Type u} {C : M.Ctx X} {f : X → M.obj} (a : DF C f) :
    DP C (fun x => Closed P A (f x)) := by
  have a1 := a.up
  have a2 := a.up.up
  unfold Closed
  vec16410

def subset (P : Modulus M) (A S : M.obj) := M.sub S (space P A)

theorem set_vec (P : Modulus M) (A : M.obj) (Q : Vec P A → Prop)
    (d : DP (singleC M) (fun x => Q (read P A x))) :
    ∃ S, subset P A S ∧ ∀ x : Vec P A, M.mem x.code S ↔ Q x := by
  obtain ⟨S,e⟩ := M.defineSet (space P A) _ d
  refine ⟨S,fun _ t => ((e _).mp t).1,fun x => ?_⟩
  have h : M.mem x.code S ↔ M.mem x.code (space P A) ∧ Q (read P A x.code) := e _
  rwa [read_code,and_iff_right x.valid] at h

theorem as_vec {S x : M.obj} (s : subset P A S) (u : M.mem x S) :
    ∃ w : Vec P A, w.code=x := ⟨⟨x,(mem_space _ _ _).mp (s _ u)⟩,rfl⟩

theorem extend {S} (sub : subset P A S) (c : Closed P A S) (fin : FiniteSet M S) (x : Vec P A) :
    ∃ T, subset P A T ∧ Closed P A T ∧ FiniteSet M T ∧
      M.sub S T ∧ M.mem x.code T := by
  obtain ⟨T,s,t⟩ := set_vec P A (fun w => ∃ y : Vec P A, ∃ r : P.R, M.mem y.code S ∧
    w=y+scale r.n x) (by vec16410)
  have inc (y : Vec P A) (m : M.mem y.code S) : M.mem y.code T := by
    apply (t _).mpr
    exact ⟨y,0,m,by change y=y+scale 0 x; rw [scale0,add_zero]⟩
  have closed : Closed P A T := by
    refine ⟨inc _ c.1,?_,?_⟩
    · intro a b p q
      obtain ⟨u,i,l,rfl⟩ := (t _).mp p
      obtain ⟨v,j,m,rfl⟩ := (t _).mp q
      exact (t _).mpr ⟨_,i+j,c.2.1 u v l m,by rw [scale_add,add_add_add_comm]⟩
    · intro a p
      obtain ⟨u,i,l,rfl⟩ := (t _).mp p
      exact (t _).mpr ⟨_,-i,c.2.2 u l,by rw [scale_neg,neg_add]⟩
  have finite : FiniteSet M T := by
    obtain ⟨U,e⟩ := M.cartesian S P.p.val
    have small := finite_mult e fin (finite_of_le (M.refl_bound _) P.p.nat)
    obtain ⟨r,f⟩ := M.defineRel T U (fun a o => ∃ y : Vec P A, ∃ i : P.R,
      o=M.ordered y.code i.n.val ∧ a=(y+scale i.n x).code) (by vec16410)
    obtain ⟨n,l,b⟩ := small
    apply finite_of_le _ l
    refine ZFCModel.trans (disjoint_codes f ?_ ?_) (small_of_equinum b)
    · intro a u
      obtain ⟨w,rfl⟩ := as_vec s u
      obtain ⟨y,i,v,rfl⟩ := (t _).mp u
      exact ⟨_,(e _).mpr ⟨_,_,v,i.lt,rfl⟩,y,i,rfl,rfl⟩
    · rintro _ _ _ _ _ _ ⟨u,i,rfl,rfl⟩ ⟨v,j,k,rfl⟩
      obtain ⟨p,q⟩ := ordered_inj (M := M) k
      rw [Vec.eq p,R.eq q]
  refine ⟨T,s,closed,finite,?_,?_⟩
  · intro y m; obtain ⟨w,rfl⟩ := as_vec (P := P) (A := A) sub m; exact inc _ m
  · exact (t _).mpr ⟨0,1,c.1,by change x=0+scale 1 x; rw [scale1,zero_add]⟩

theorem finite_span {F} (s : subset P A F) (a : FiniteSet M F) :
    ∃ T, subset P A T ∧ Closed P A T ∧ FiniteSet M T ∧ M.sub F T := by
  obtain ⟨n,hn,b⟩ := a
  refine N.ind (P := fun i => ∀ D, M.sub D (space P A) → M.Equinum D i.val →
    ∃ T, M.sub T (space P A) ∧ Closed P A T ∧ FiniteSet M T ∧ M.sub D T) ?_ ?_ ?_ ⟨n,hn⟩ F s b
  · apply DP.every; apply DP.imp
    · vec16410
    apply DP.imp
    · vec16410
    apply DP.some; apply DP.both
    · vec16410
    apply DP.both
    · apply defClosed; vec16410
    apply DP.both
    · apply DP.finite; vec16410
    vec16410
  · intro D _ e
    let z := (0 : Vec P A).code
    have q (v : Vec P A) (w : M.mem v.code (M.singleton z)) : v=0 :=
      Vec.eq ((M.singleton_iff_mem _ _).mp w)
    have v := (M.singleton_iff_mem z z).mpr rfl
    refine ⟨_,fun _ u => ((M.singleton_iff_mem _ _).mp u).symm ▸ (0 : Vec P A).valid,
      ⟨v,?_,?_⟩,M.finite_single z,?_⟩
    · intro x y u w; rw [q _ u,q _ w,zero_add]; exact v
    · intro x u; rw [q _ u,neg_zero]; exact v
    · rw [empty_count e]; exact fun _ w => (M.laws.empty_spec _ w).elim
  intro i ih D l e
  obtain ⟨x,C,m,u,p⟩ := remove_point (n := i) e
  obtain ⟨w,rfl⟩ := as_vec (A := A) (P := P) l m
  obtain ⟨S,v,g,f,r⟩ := ih C (fun _ z => l _ ((p _).mpr (.inl z))) u
  obtain ⟨T,j,c,d,o,a⟩ := extend v g f w
  exact ⟨T,j,c,d,fun _ q => ((p _).mp q).elim (fun z => o _ (r _ z)) fun z => z.symm ▸ a⟩
end IU16410.Vec
