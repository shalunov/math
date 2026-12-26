import IU4103Continuity
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}
variable {A X Y O P I : V}
variable {o β κ γ : V}

/-- A graph in V. Each finite output prefix has one input prefix length
that works uniformly for every internal pair of arguments. -/
def binaryInjection (w X U M : V) :=
  maps M X U ∧ (∀ x y a, val M x a → val M y a → x = y) ∧
  ∀ n, n ∈ w → ∃ i, i ∈ w ∧ ∀ x y a b, val M x a → val M y b →
    agreesBelow i x y → agreesBelow n a b

theorem realizesUnique (H : ZF V) (a' : Board w t d z o) (g : maps f w B)
    (gs : strategy w s) (bits : ∀ x, x ∈ U → sub x w)
    (u : realizes f w t d z o s U x a) (p : realizes f w t d z o s U x b) : a = b := by
  have eq (n : V) (nw : n ∈ w) : n ∈ a ↔ n ∈ b := by
    obtain ⟨j,jw,sj⟩ := a'.nat.1.2 _ nw
    obtain ⟨i,v⟩ := total a'.twice.map jw
    exact finiteDependence H a' g gs v (fun _ _ => Iff.rfl) u p n (succMem sj)
  exact ext H fun n => ⟨fun l => (eq n (bits _ u.1 n l)).mp l,
    fun l => (eq n (bits _ p.1 n l)).mpr l⟩

theorem splittingInjection (H : ZF V) (a' : Board w t d z o) (g : maps f w B)
    (gs : strategy w s) (bits : ∀ x, x ∈ U → sub x w) (pow : ∀ x, x ∈ X ↔ sub x w)
    (win : ∀ r, maps r w w → obey w t s r True → queryWin f w t o U r) :
    ∃ M, binaryInjection w X U M := by
  obtain ⟨M,hM,k⟩ := makeGraph (A:=el X) (B:=el U) H ⟨X,fun _ => Iff.rfl⟩
    (realizes f w t d z o s U)
    (ex (both (pairF 1 2 0) (realizesF 3 4 5 6 7 8 9 10 2 0)))
    (push f (push w (push t (push d (push z (push o (push s (fun _ => U)))))))) (by intros; simp only [exS,andS,pairS,realizesS,push])
    (fun _ _ _ p => p.1) (by
      intro x _
      obtain ⟨r,p⟩ := duelExists H a' gs w x
      obtain ⟨v,vu,l⟩ := win r p.1 (fun i iw q => duelObeys H gs p i iw
        (iff_of_true (q.mpr trivial) rfl))
      have v' : realizes f w t d z o s U x v := ⟨vu,r,p,l⟩
      exact ⟨v,fun _ => ⟨fun t' => realizesUnique H a' g gs bits t' v',fun e => e.symm ▸ v'⟩⟩)
  refine ⟨M,hM,?_,?_⟩
  · intro x y v u u'
    obtain ⟨hx,_,r,p,l⟩ := (k x v).mp u
    obtain ⟨hy,_,r',p',l'⟩ := (k y v).mp u'
    have eq := runEq H (omegaOrd H a'.nat) (fixedFn (f:=f) a' gs v)
      (followsFixed H a' g p l) (followsFixed H a' g p' l')
    subst r'
    exact duelInj H a' ((pow x).mp hx) ((pow y).mp hy) p p'
  · intro n nw
    obtain ⟨i,v⟩ := total a'.twice.map nw
    refine ⟨i,(typed a'.twice.map v).2,?_⟩
    intro x y a b u l e
    exact finiteDependence H a' g gs v e ((k x a).mp u).2 ((k y b).mp l).2

theorem noWinningQueries (H : ZF V) (ad : AD w) (a' : Board w t d z o)
    (g : maps f w B) (gs : strategy w s) (bits : ∀ x, x ∈ U → sub x w)
    (wo : wellOrderable U)
    (win : ∀ r, maps r w w → obey w t s r True → queryWin f w t o U r) : False := by
  obtain ⟨X,pow⟩ := H.2.2.2.2.2.1 w
  obtain ⟨M,h,inj,_⟩ := splittingInjection H a' g gs bits pow win
  obtain ⟨β,ob,e⟩ := wo
  exact cantWellOrder H a'.nat ad pow ⟨β,ob,compose H ⟨M,h,inj⟩ e⟩
end IU4103
