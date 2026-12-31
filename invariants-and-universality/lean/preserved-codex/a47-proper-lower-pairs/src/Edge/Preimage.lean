import Edge.Price
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

open CohenInternal

def paid (e : N M) (P : Real M) (k n t : N M) (F : Real M → Prop) (V : Real M) :=
  ∃ X, trial e P X n t V ∧ F X ∧ ¬ heavy e P k t X n

theorem paidR (e : N M) (P : Real M) (k n t : N M) (r : Region M F) :
    Region M (paid e P k n t F) := by
  intro Γ A v a
  apply D.exR
  let z := RV.view (IU823FO.V.last A)
  exact (LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) z (Num.const _)
    (Num.const _) a.up).and ((r z).and (heavyD _ _ _ _ z (Num.const _)).neg)

theorem paidL (e : N M) (P : Real M) (k n t : N M) (F : Real M → Prop) :
    Local t (paid e P k n t F) := by
  rintro _ _ h ⟨X,a,b⟩
  exact ⟨X,trialL _ _ _ _ _ _ _ h a,b⟩

def debit (e : N M) (P : Real M) (k n t : N M) (F : Real M → Prop)
    (i : N M) (X V : Real M) := paid e P k n t F V ∧ trial e P X i t V

theorem debitR (e : N M) (P : Real M) (k n t : N M) (r : Region M F) (i : N M) (X : Real M) :
    Region M (debit e P k n t F i X) :=
  fun a => (paidR _ _ _ _ _ r a).and (trialR _ _ _ _ _ a)

theorem debitL (e : N M) (P : Real M) (k n t : N M) (F : Real M → Prop) (i : N M) (X : Real M) :
    Local t (debit e P k n t F i X) :=
  fun _ _ h a => ⟨paidL _ _ _ _ _ _ _ _ h a.1,trialL _ _ _ _ _ _ _ h a.2⟩

theorem debitD (e : N M) (P : Real M) (k n t : N M) (r : Region M F) (a : Num A p) (b : RV A x) :
    Num A (fun z => size (debit e P k n t F (p z) (x z)) t) := by
  apply countD (P:=fun z => slice (debit e P k n t F (p z) (x z)) t)
  apply D.exR
  let v := RV.view (IU823FO.V.last A.up)
  exact ((Num.norm (IU823FO.V.last A)).up.eq (cylD v (Num.const _))).and
    ((paidR _ _ _ _ _ r v).and (LeastPredecessor.Internal.trialD (Num.const _)
      (RV.const _) b.up.up a.up.up (Num.const _) v))

theorem debit_split (e : N M) (P : Real M) (k t : N M) (r : Region M F) (u : i < n)
    (a : Agree B X i) (b : Agree B Y i) (g : bit X i = 0) (f : bit Y i = 1) :
    size (debit e P k n t F i B) t = plus (size (debit e P k n t F (S i) X) t)
      (size (debit e P k n t F (S i) Y) t) := by
  apply size_add (debitR _ _ _ _ _ r _ _) (debitR _ _ _ _ _ r _ _) (debitL _ _ _ _ _ _ _ _)
    (fun _ p q => trial_sep g f p.2 q.2)
  intro V
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨Z,d,s⟩ := p
    rcases bit_cases Z i with l|l
    · exact .inl ⟨⟨Z,d,s⟩,trial_child a q u d (g.trans l.symm)⟩
    exact .inr ⟨⟨Z,d,s⟩,trial_child b q u d (f.trans l.symm)⟩
  rintro (⟨p,q⟩|⟨p,q⟩)
  · exact ⟨p,trial_parent a q⟩
  exact ⟨p,trial_parent b q⟩

theorem debit_leaf (e : N M) (P : Real M) (k : N M) (r : Region M F) (l : Local n F)
    (u : n ≤ t) (X : Real M) :
    size (debit e P k n t F n X) t ≤ stretch (size (part F X n) t) k := by
  by_cases h : ∃ V, debit e P k n t F n X V
  · obtain ⟨V,⟨Y,b,d,p⟩,a⟩ := h
    have c : Agree X Y n := fun i v => out_definite (a i v) (b i v)
    have eq : part F X n = box X n t := by
      funext Z
      exact propext ⟨fun z => ⟨u,z.1⟩,fun z => ⟨z.2,l Y Z
        (fun i v => (c _ v).symm.trans (z.2 _ v)) d⟩⟩
    rw [eq]
    exact ll (size_mono (debitR _ _ _ _ _ r _ _) (trialR e P X n t) _ fun _ v => v.2)
      ((total _ _).resolve_right fun q => p (heavy_change c q))
  rw [size_nil (not_exists.mp h)]
  exact zle _

theorem paid_price (e : N M) (P : Real M) (k : N M) (r : Region M F) (l : Local n F)
    (u : n ≤ t) : size (paid e P k n t F) t ≤ stretch (size F t) k := by
  have d : Local t F := fun _ _ a => l _ _ (a.mono u)
  let L i X := size (debit e P k n t F i X) t ≤ stretch (size (part F X i) t) k
  have h : L 0 P := by
    refine tree (L:=L) (n:=n) ?_ (debit_leaf _ _ _ r l u) ?_ _
    · exact fun a b => (debitD _ _ _ _ _ r a b).le (stretchD (partD r b a t) (Num.const _))
    intro i X v ih
    obtain ⟨Y,b,g⟩ := Exit.bit_split X i 0 (.inl rfl)
    obtain ⟨Z,c,f⟩ := Exit.bit_split X i 1 (.inr rfl)
    unfold L
    rw [debit_split _ _ _ _ r v b c g f,part_split r d (tll v u) b c g f,stretch_add]
    exact sum_mono (ih Y b) (ih Z c)
  have eq : debit e P k n t F 0 P = paid e P k n t F := by
    funext V
    exact propext ⟨And.left,fun a => ⟨a,fun i l => (lt0 i l).elim⟩⟩
  unfold L at h
  rwa [eq,part_zero] at h

end Edge
