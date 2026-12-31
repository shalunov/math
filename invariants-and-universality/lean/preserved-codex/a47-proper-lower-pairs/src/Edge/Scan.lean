import Edge.Atom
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

open Directed
variable {φ ψ : Real M → Real M} {D : N M → N M → Real M → Prop}

def Scan (B : Real M) (φ : Real M → Real M) :=
  (∀ {Z : N M → Real M}, Digits B Z → Digits B (fun i => φ (Z i))) ∧
  ∃ μ, Computes (bit B) μ ∧ ∀ X Y n, Agree X Y (μ n) → Agree (φ X) (φ Y) n

theorem Scan.self (B : Real M) : Scan B (fun V => V) :=
  ⟨fun t => t,_,ident,fun _ _ _ t => t⟩

theorem Scan.fixed (u : TLe X B) : Scan B (fun _ => X) :=
  ⟨fun _ => Digits.fixed u,_,ident,fun _ _ _ _ => same _ _⟩

theorem Scan.pair (f : Scan B φ) (g : Scan B ψ) : Scan B (fun V => join (φ V) (ψ V)) := by
  obtain ⟨a,μ,u,h⟩ := f
  obtain ⟨b,ν,v,c⟩ := g
  exact ⟨fun z => (a z).weave (b z),_,u.add v,fun X Y n t =>
    LeastPredecessor.Internal.weave (h X Y n (t.mono (leP _ _))) (c X Y n (t.mono (leQ _ _)))⟩

theorem Scan.after (f : Scan B φ) (g : Scan B ψ) : Scan B (fun V => φ (ψ V)) := by
  obtain ⟨a,μ,u,h⟩ := f
  obtain ⟨b,ν,v,c⟩ := g
  exact ⟨fun z => a (b z),_,v.ap u,fun X Y n t => h _ _ _ (c X Y (μ n) t)⟩

theorem Scan.first (B : Real M) : Scan B fstTape := by
  constructor
  · intro Z z
    apply (z.get ident.left (ident.right.add ident.right)).cong
    intro i
    obtain ⟨X,Y,p⟩ := join_surj (Z (lo i))
    dsimp only;rw [p,fst_join]
    exact (join_spec X Y _).1
  refine ⟨_,ident.add ident,?_⟩
  intro X Y n h
  obtain ⟨U,V,rfl⟩ := join_surj X
  obtain ⟨W,G,rfl⟩ := join_surj Y
  rw [fst_join,fst_join]
  exact (Energy.agree_parts h).1

theorem Scan.second (B : Real M) : Scan B sndTape := by
  constructor
  · intro Z z
    apply (z.get ident.left (ident.right.add ident.right).succ).cong
    intro i
    obtain ⟨X,Y,p⟩ := join_surj (Z (lo i))
    dsimp only;rw [p,snd_join]
    exact (join_spec X Y _).2
  refine ⟨_,ident.add ident,?_⟩
  intro X Y n h
  obtain ⟨U,V,rfl⟩ := join_surj X
  obtain ⟨W,G,rfl⟩ := join_surj Y
  rw [snd_join,snd_join]
  exact (Energy.agree_parts h).2

theorem mark_bound (k : N M) : IU823FO.cut (hi k) 1 ≤ k := by
  have e := (pick_iff (0 : N M) (fun b => ∃ a, cp a b = k) (hi k)).mp rfl
  have v : hi k ≤ k := by
    rcases e with ⟨⟨a,l⟩,_⟩|⟨p,_⟩
    · exact ll (cpR a _) (.inl l)
    rw [p];exact zle _
  apply ll _ v
  rcases total 1 (hi k) with u|u
  · obtain ⟨i,t⟩ := apart u
    rw [t,Listing.cut_plus]
    exact leQ _ _
  rw [(cut_le _ _).mpr (le_of_lt u)]
  exact zle _

theorem Scan.change (f : Scan B φ) (g : Scan B ψ) (i : N M) :
    Scan B (fun V => perm (φ V) (ψ V) i) := by
  obtain ⟨a,μ,u,h⟩ := f
  obtain ⟨b,ν,v,c⟩ := g
  constructor
  · intro Z z
    let w := (Check.eq (ident (o:=bit B)).right.left (kon i)).choose
      (ident.right.right.ifz (kon 0) ((a z).get ident.left (ident.right.right.cut (kon 1)))) (kon 0)
    apply ((b z).get ident.left ident.right |>.bx w).cong
    intro j
    dsimp only;rw [perm,Inverse.toggle_bit,mask_bit]
    rfl
  refine ⟨_,u.add v,?_⟩
  intro X Y n t k r
  dsimp only;rw [perm,perm,Inverse.toggle_bit,Inverse.toggle_bit,mask_bit,mask_bit,mark,mark,
    c X Y n (t.mono (leQ _ _)) k r,h X Y n (t.mono (leP _ _)) _ (llt (mark_bound _) r)]

def Presented (B : Real M) (F : Real M → Prop) :=
  ∃ D, Stages B D ∧ ∀ V, lim D V ↔ F V

theorem Presented.of_eq (p : Presented B F) (h : ∀ V, F V ↔ H V) : Presented B H :=
  (funext fun V => propext (h V) : F = H) ▸ p

theorem Presented.both (p : Presented B F) (q : Presented B H) :
    Presented B (fun V => F V ∧ H V) := by
  obtain ⟨D,d,a⟩ := p
  obtain ⟨G,g,b⟩ := q
  let T j t V := D j t V ∧ G j t V
  have u : Stages B T :=
    ⟨fun _ _ _ _ h v => ⟨d.localAt _ _ _ _ h v.1,g.localAt _ _ _ _ h v.2⟩,
      fun _ _ _ l _ v => ⟨d.grow _ _ _ l _ v.1,g.grow _ _ _ l _ v.2⟩,
      (d.check ident.left ident.right.left ident.right.right).both
        (g.check ident.left ident.right.left ident.right.right)⟩
  refine ⟨T,u,fun V => ?_⟩
  dsimp only;rw [←a,←b]
  constructor
  · exact fun h => ⟨fun j => (h j).imp fun _ r => r.1,fun j => (h j).imp fun _ r => r.2⟩
  rintro ⟨v,w⟩ j
  obtain ⟨t,r⟩ := v j
  obtain ⟨s,q⟩ := w j
  exact ⟨plus t s,d.grow _ _ _ (leP _ _) _ r,g.grow _ _ _ (leQ _ _) _ q⟩
end Edge
