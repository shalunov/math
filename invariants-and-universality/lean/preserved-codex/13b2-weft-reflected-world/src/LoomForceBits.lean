import LoomDiscrepancy
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}

theorem earlier_bits (sys : System V P L T D₀ φ ψ)
    (h : Workbook V φ θ P L π k Γ) (e : Encodes θ Printed)
    (r : Rise.Ready V P L A) (d : BitGuard V ζ P L Γ A)
    (g : Generic (internalOrder sys.iter.orderOn) G)
    (z : LocalFilter V P L A I) (p₀ : V.mem p P) (p₁ : V.mem p A) (v : V.atPair p a x)
    (u₀ : ∀ y, V.mem y P → V.mem y A → early V y a → (y ∈ G ↔ y ∈ I)) (i₀ : V.mem i V.omega) :
    (∃ y ∈ G, Yes V ζ Γ a x i y) ↔ ∃ y ∈ I, Yes V ζ Γ a x i y := by
  obtain ⟨_,_,dom,_,_,_,_,l,_⟩ := r
  obtain ⟨_,_,bound,u⟩ := sys.iter.supports _ p₀
  have a₀ := bound _ ((u _).mp ⟨_,v⟩)
  obtain ⟨Q,c⟩ := cut_exists V P a
  obtain ⟨R,t⟩ := cut_exists V P (V.succ a)
  obtain ⟨s,_⟩ := mount sys a₀ c t
  obtain ⟨_,_,_,_,m⟩ := unpack h sys e s
  constructor
  · rintro ⟨b,f,i'⟩
    obtain ⟨D,n,j⟩ := d a p x i (dom _ _ p₀ p₁ ⟨_,v⟩) p₁ p₀ v i₀
    obtain ⟨X,b',o,w⟩ := demand_at sys.iter (.inl a₀) c l n (guards_dense sys.iter c j)
    obtain ⟨y,y₀,y₁,y₂⟩ := z.meets X b' o
    obtain ⟨q,q₀,q₁,q₂⟩ := w _ y₂ y₁
    obtain ⟨q₃,q₄,q₅⟩ := (j _).mp q₀
    have j₀ := z.weak _ y₀ _ q₁ q₃ q₂
    have q₆ := (u₀ q q₃ q₁ q₄).mpr j₀
    refine ⟨q,j₀,q₅.resolve_right ?_⟩
    intro l₀
    obtain ⟨b₁,b₂⟩ := (m _ _ _ _).mp i'
    obtain ⟨a',a'₀,v₁,v₂⟩ := (s.before g).directed q ⟨q₆,(c _).mpr ⟨q₃,q₄⟩⟩ b ⟨f,b₁⟩
    obtain ⟨j₁,j₂⟩ := (c _).mp a'₀.2
    exact l₀ _ j₁ j₂ v₁.2.2 ((m _ _ _ _).mpr
      ⟨a'₀.2,signal_down s.site ((s.site.edge _ _).mpr v₂) b₂⟩)
  rintro ⟨y,v,k⟩
  obtain ⟨y₀,y₁⟩ := (c _).mp ((m _ _ _ _).mp k).1
  exact ⟨_,(u₀ _ y₀ (z.inside _ v).1 y₁).mpr v,k⟩

def Induces (V : ZFCModel.{0}) (e : Inclusion V E)
    (ζ : Formula) (π Γ P A : V.obj) (t : V.obj → E.obj) (I : Set V.obj) :=
  ∀ p, V.mem p P → V.mem p A →
    (p ∈ I ↔ ∀ a x, V.atPair p a x → At V e I ζ π Γ a x (t a))

theorem same_filter (sys : System V P L T D₀ φ ψ)
    (h : Workbook V φ θ P L π k Γ) (c : Encodes θ Printed)
    (r : Rise.Ready V P L A) (d : BitGuard V ζ P L Γ A)
    (g : Generic (internalOrder sys.iter.orderOn) G) {t : V.obj → E.obj}
    (g₀ : InternalTrace e A G) (i₀ : InternalTrace e A I)
    (z : LocalFilter V P L A I) (v : Induces V e ζ π Γ P A t G) (w : Induces V e ζ π Γ P A t I) :
    I = Trace V A G := by
  have eq (p) (p₀ : V.mem p P) (p₁ : V.mem p A) : p ∈ G ↔ p ∈ I := by
    apply Classical.byContradiction
    intro n
    obtain ⟨b,y,u,l,m,j,f⟩ := first_difference sys.iter i₀ g₀ p₀ p₁ n
    apply j
    rw [v _ u l,w _ u l]
    refine forall_congr' fun a => forall_congr' fun x => imp_congr_right fun yx =>
      exists_congr fun _ => and_congr_left fun _ => and_congr_right fun _ =>
        forall_congr' fun _ => imp_congr_right fun i => iff_congr Iff.rfl ?_
    exact earlier_bits sys h c r d g z u l yx (f a (m _ ⟨_,yx⟩)) i
  ext p
  exact ⟨fun l => ⟨(z.inside _ l).1,(eq _ (z.inside _ l).2 (z.inside _ l).1).mpr l⟩,
    fun l => (eq _ (g.valid _ l.2) l.1).mp l.2⟩

end IU13B2.Dyadic.InternalTree.Loom
