import DyaReals
/-! Finite means bijective to a member of internal omega. Closure under adjoining
one point is iterated by first-order induction in the receiving model. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}


variable {A X Y K b : V.obj}

theorem empty_finite (V : ZFCModel.{0}) : FiniteSet V V.empty :=
  finite_of_le (V.refl_bound _) V.laws.infinity.1.1

theorem finite_add {x : V.obj} (h : FiniteSet V A) : FiniteSet V (V.adjoin A x) := by
  by_cases e : V.mem x A
  · have k : V.adjoin A x = A := V.laws.ext _ _ fun z =>
      (V.adjoin_iff _ _ _).trans ⟨fun t => t.elim id (fun u => u.symm ▸ e),Or.inl⟩
    rw [k]
    exact h
  · exact finite_adjoin h e

def Family (V : ZFCModel.{0}) (X K : V.obj) :=
  ∀ A, V.mem A K ↔ V.sub A X ∧ FiniteSet V A

theorem family_exists (V : ZFCModel.{0}) (X : V.obj) : ∃ K, Family V X K := by
  obtain ⟨K,h⟩ := V.cut (V.power X) (V.env V.omega)
    (fun s => ∃ n, V.mem n (s 1) ∧ V.Equinum (s 0) n) (by sets16410)
  exact ⟨K,fun a => (h a).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)⟩

theorem closed_finite (init : V.mem V.empty K)
    (add : ∀ B x, V.mem B K → V.mem x X → V.mem (V.adjoin B x) K)
    (sub : V.sub A X) (fin : FiniteSet V A) : V.mem A K := by
  obtain ⟨n,hn,f,hf,i,o⟩ := fin
  let part (m B : V.obj) := ∀ x, V.mem x B ↔ V.mem x A ∧
    ∃ j, V.atPair f x j ∧ V.mem j m
  have all : ∀ m, V.mem m V.omega → V.sub m n → ∃ B, V.mem B K ∧ part m B := by
    refine V.induct (push n (push K (push A (V.env f))))
      (fun s => V.sub (s 0) (s 1) → ∃ B, V.mem B (s 2) ∧ ∀ x, V.mem x B ↔
        V.mem x (s 3) ∧ ∃ j, V.atPair (s 4) x j ∧ V.mem j (s 0)) (by int16410) ?_ ?_
    · intro _
      refine ⟨_,init,fun x => ⟨fun t => (V.laws.empty_spec _ t).elim,?_⟩⟩
      exact fun ⟨_,j,_,m⟩ => (V.laws.empty_spec j m).elim
    intro m _ ih e
    change V.sub (V.succ m) n at e
    change V.sub m n → ∃ B, V.mem B K ∧ part m B at ih
    obtain ⟨B,hB,t⟩ := ih (fun _ k => e _ ((V.mem_succ _ _).mpr (.inl k)))
    obtain ⟨x,hx,u⟩ := o m (e _ ((V.mem_succ _ _).mpr (.inr rfl)))
    refine ⟨_,add B x hB (sub _ hx),?_⟩
    change part (V.succ m) (V.adjoin B x)
    intro z
    rw [V.adjoin_iff,t]
    constructor
    · rintro (⟨a,j,v,l⟩|rfl)
      · exact ⟨a,j,v,(V.mem_succ _ _).mpr (.inl l)⟩
      · exact ⟨hx,_,(hf.2 _ hx).2,(V.mem_succ _ _).mpr (.inr u)⟩
    · rintro ⟨a,j,v,l⟩
      rcases (V.mem_succ _ _).mp l with b|b
      · exact .inl ⟨a,j,v,b⟩
      · exact .inr (i _ _ a hx ((map_at hf v).trans (b.trans u.symm)))
  obtain ⟨B,hB,t⟩ := all _ hn (fun _ q => q)
  have e : A = B := V.laws.ext _ _ fun x =>
    ⟨fun h => (t x).mpr ⟨h,_,(hf.2 _ h).2,(hf.2 _ h).1⟩,fun h => ((t x).mp h).1⟩
  exact e.symm ▸ hB

variable {G : Set V.obj} (g : Generic (first V) G)

noncomputable def emb : Inclusion V (Ext g) :=
  ⟨ck g,fun _ _ h => check_injective (pres V) g h,old_members (pres V) g⟩

theorem check_add (a x : V.obj) :
    (emb g).j (V.adjoin a x) = (Ext g).adjoin ((emb g).j a) ((emb g).j x) := by
  let e := emb g
  apply (Ext g).laws.ext
  intro t
  rw [e.members,(Ext g).adjoin_iff,e.members]
  constructor
  · rintro ⟨y,h,rfl⟩
    rcases (V.adjoin_iff _ _ _).mp h with b|b
    · exact .inl ⟨y,b,rfl⟩
    · exact .inr (congrArg _ b)
  · rintro (⟨y,h,rfl⟩|h)
    · exact ⟨_,(V.adjoin_iff _ _ _).mpr (.inl h),rfl⟩
    · exact ⟨x,(V.adjoin_iff _ _ _).mpr (.inr rfl),h.symm⟩

theorem up_sub {x y : V.obj} (h : V.sub x y) : (Ext g).sub ((emb g).j x) ((emb g).j y) := by
  intro t m
  obtain ⟨z,hz,rfl⟩ := ((emb g).members _ _).mp m
  exact ((emb g).mem _ _).mpr (h _ hz)

theorem down_sub {x y : V.obj} (h : (Ext g).sub ((emb g).j x) ((emb g).j y)) : V.sub x y :=
  fun z t => ((emb g).mem _ _).mp (h _ (((emb g).mem z x).mpr t))

theorem up_finite (h : FiniteSet V A) : FiniteSet (Ext g) ((emb g).j A) := by
  let e := emb g
  obtain ⟨n,hn,f,m,i,o⟩ := h
  have a (x) (hx : V.mem x A) : (Ext g).atPair (e.j f) (e.j x) (e.j (V.app f x)) :=
    (e.graph _ _ _).mpr (m.2 _ hx).2
  have rel : (Ext g).Rel (e.j A) (e.j n) (e.j f) ((Ext g).atPair (e.j f)) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro t ht
    obtain ⟨u,b,rfl⟩ := (e.members _ _).mp ht
    obtain ⟨x,hx,rfl⟩ := m.1 _ b
    exact ⟨_,_,(e.mem _ _).mpr hx,(e.mem _ _).mpr (m.2 _ hx).1,e.ordered _ _⟩
  have mm : (Ext g).Map (e.j f) (e.j A) (e.j n) := by
    refine (rel.map ?_).1
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp hz
    refine ⟨_,(e.mem _ _).mpr (m.2 _ hx).1,a x hx,?_⟩
    intro t ht p
    obtain ⟨y,_,rfl⟩ := (e.members _ _).mp ht
    exact congrArg e.j (map_at m ((e.graph _ _ _).mp p)).symm
  refine ⟨e.j n,(e.mem n V.omega).mpr hn,e.j f,mm,?_,?_⟩
  · intro u v hu hv t
    obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp hu
    obtain ⟨y,hy,rfl⟩ := (e.members _ _).mp hv
    rw [map_at mm (a _ hx),map_at mm (a _ hy)] at t
    exact congrArg e.j (i _ _ hx hy (e.inj _ _ t))
  · intro t ht
    obtain ⟨y,hy,rfl⟩ := (e.members _ _).mp ht
    obtain ⟨x,hx,k⟩ := o _ hy
    exact ⟨_,(e.mem _ _).mpr hx,(map_at mm (a x hx)).trans (congrArg e.j k)⟩

theorem finite_old {U : (Ext g).obj} (s : (Ext g).sub U ((emb g).j X))
    (h : FiniteSet (Ext g) U) : ∃ B, V.sub B X ∧ FiniteSet V B ∧ (emb g).j B = U := by
  let e := emb g
  obtain ⟨K,k⟩ := family_exists V X
  have z : (Ext g).mem (Ext g).empty (e.j K) :=
    (e.mem V.empty _).mpr ((k _).mpr ⟨fun _ t => (V.laws.empty_spec _ t).elim,empty_finite V⟩)
  have add (B x) (b : (Ext g).mem B (e.j K)) (t : (Ext g).mem x (e.j X)) :
      (Ext g).mem ((Ext g).adjoin B x) (e.j K) := by
    obtain ⟨D,r,rfl⟩ := (e.members _ _).mp b
    obtain ⟨u,v,rfl⟩ := (e.members _ _).mp t
    obtain ⟨sub,f⟩ := (k _).mp r
    rw [← check_add]
    apply (e.mem _ _).mpr
    exact (k _).mpr ⟨fun y hy => ((V.adjoin_iff _ _ _).mp hy).elim (sub y)
      (fun b => b.symm ▸ v),finite_add f⟩
  obtain ⟨B,u,rfl⟩ := (e.members _ _).mp (closed_finite z add s h)
  exact ⟨B,((k _).mp u).1,((k _).mp u).2,rfl⟩

end IU13B2.Dyadic
