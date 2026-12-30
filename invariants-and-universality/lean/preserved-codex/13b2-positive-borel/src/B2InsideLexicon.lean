import B2InsideColumns
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

variable {A D L c : V.obj} {N : SharpTruthFrame V U A}

structure Lexicon (V : ZFCModel.{0}) where
  C : V.obj
  el : V.obj
  er : V.obj
  ml : V.obj
  mr : V.obj
  markTag : V.obj
  l : V.obj
  r : V.obj
  b : V.obj
  K : V.obj
  syntaxOk : ∃ D, sharpLiteralSyntax V D C el er ml mr markTag l r b
  rank : V.Map K C V.omega
  less : sharpChildren V C K l r b

theorem lexicon_exists (V : ZFCModel.{0}) : Nonempty (Lexicon V) := by
  obtain ⟨D,C,K,p,k,s,f,t⟩ := sharp_grammar_decoder V V.omega
    (sharpChildrenTags V) (sharpLiteralMasks V)
  obtain ⟨el,e⟩ := f (sharpTag V 0)
  obtain ⟨er,g⟩ := f (sharpTag V 1)
  obtain ⟨ml,u⟩ := f (sharpTag V 2)
  obtain ⟨mr,v⟩ := f (sharpTag V 3)
  obtain ⟨markTag,w⟩ := f (sharpTag V 4)
  obtain ⟨i,j,a⟩ := sharp_child_tags V
  obtain ⟨l,r₁,q₁⟩ := t _ i
  obtain ⟨r,r₂,q₂⟩ := t _ j
  obtain ⟨b,r₃,q₃⟩ := t _ a
  refine ⟨C,el,er,ml,mr,markTag,l,r,b,K,⟨D,p,s,e,g,u,v,w,r₁,r₂,r₃⟩,k,?_⟩
  intro c d m n
  rcases n with n|n|n
  · have h := (sharp_rel_bound r₁ _ _ n).2
    exact ⟨h,q₁ _ _ m h n⟩
  · have h := (sharp_rel_bound r₂ _ _ n).2
    exact ⟨h,q₂ _ _ m h n⟩
  have h := (sharp_rel_bound r₃ _ _ n).2
  exact ⟨h,q₃ _ _ m h n⟩

theorem inside_rel_unique {b d m n : V.obj} {r : V.obj → V.obj → Prop}
    (l : V.Rel b d m r) (t : V.Rel b d n r) : m = n := by
  apply V.laws.ext
  intro z
  constructor
  · intro u
    obtain ⟨x,y,i,j,rfl⟩ := l.1 z u
    exact (t.2 _ _ i j).mpr ((l.2 _ _ i j).mp u)
  intro u
  obtain ⟨x,y,i,j,rfl⟩ := t.1 z u
  exact (l.2 _ _ i j).mpr ((t.2 _ _ i j).mp u)

def lexFit (N : SharpTruthFrame V U A) (L : Lexicon V) :=
  N.C = L.C ∧ N.EL = L.el ∧ N.ER = L.er ∧ N.ML = L.ml ∧ N.MR = L.mr ∧
  N.Mk = L.markTag ∧ N.Fl = L.l ∧ N.Fr = L.r ∧ N.Bdy = L.b

theorem parserOn.lexFit (s : parserOn N D) (L : Lexicon V) : lexFit N L := by
  obtain ⟨p,z,el,er,ml,mr,markTag,l,r,b⟩ := s
  obtain ⟨D',p',z',el',er',ml',mr',markTag',l',r',b'⟩ := L.syntaxOk
  have eq : D = D' := V.laws.ext _ _ fun x => (p x).trans (p' x).symm
  subst D'
  have c : N.C = L.C := V.laws.ext _ _ fun x => (z x).trans (z' x).symm
  rw [c] at el er ml mr markTag l r b
  exact ⟨c,inside_rel_unique el el',inside_rel_unique er er',inside_rel_unique ml ml',
    inside_rel_unique mr mr',inside_rel_unique markTag markTag',inside_rel_unique l l',
    inside_rel_unique r r',inside_rel_unique b b'⟩

end IU13B2.Dyadic.InternalTree.Loom
