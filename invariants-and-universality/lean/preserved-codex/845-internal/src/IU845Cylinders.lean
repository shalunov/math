import IU845Recursion
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C A X k a b t T S : M}

def Before (k a b : M) := ∃ j, j ∈ₘ k ∧ MatchBits j a b ∧ ¬ j ∈ₘ a ∧ j ∈ₘ b
def Fav (k a b : M) := MatchBits k a b ∨ Before k a b

theorem Fav.anti (h : Fav k a b) (e : Fav k b a)
    (Z : ZF M) (hw : Omega w) (hk : k ∈ₘ w) : MatchBits k a b := by
  rcases h with m|⟨i,ik,mi,ia,ib⟩
  · exact m
  rcases e with m|⟨j,jk,mj,jb,ja⟩
  · exact fun l hl => (m l hl).symm
  rcases Z.compareNat hw i (Z.transOmega hw k hk i ik)
      j (Z.transOmega hw k hk j jk) with rfl|ij|ji
  · exact (jb ib).elim
  · exact (ia ((mj i ij).mp ib)).elim
  · exact (jb ((mi j ji).mp ja)).elim

set_option maxHeartbeats 500000 in
theorem ZF.firstBits (Z : ZF M) (hw : Omega w) (ne : ∃ a, a ∈ₘ A) :
    ∀ k, k ∈ₘ w → ∃ a, a ∈ₘ A ∧ ∀ b, b ∈ₘ A → Fav k a b := by
  apply Z.omegaInd hw (fun k => ∃ a, a ∈ₘ A ∧ ∀ b, b ∈ₘ A → Fav k a b)
  · unfold Fav Before MatchBits
    by_formula
  · obtain ⟨a,ha⟩ := ne
    exact fun z hz => ⟨a,ha,fun _ _ => .inl (fun i hi => (hz i hi).elim)⟩
  · rintro k kw ⟨a,ha,m⟩ l h
    have up (b c : M) (ab : MatchBits k a b) (ac : Before k a c) : Before l b c := by
      obtain ⟨i,ik,eq,na,ic⟩ := ac
      exact ⟨i,(h i).mpr (.inl ik),fun j ji =>
        (ab j (Z.natTrans hw k kw i ik j ji)).symm.trans (eq j ji),
        fun ib => na ((ab i ik).mpr ib),ic⟩
    by_cases ex : ∃ b, b ∈ₘ A ∧ MatchBits k a b ∧ ¬ k ∈ₘ b
    · obtain ⟨b,hb,ab,nb⟩ := ex
      refine ⟨b,hb,?_⟩
      intro c hc
      rcases m c hc with ac|ac
      · have bc : MatchBits k b c := fun j jk => (ab j jk).symm.trans (ac j jk)
        by_cases kc : k ∈ₘ c
        · exact .inr ⟨k,(h k).mpr (.inr rfl),bc,nb,kc⟩
        · refine .inl ?_
          intro j jl
          rcases (h j).mp jl with jk|rfl
          · exact bc j jk
          · exact iff_of_false nb kc
      · exact .inr (up b c ab ac)
    · have ka : k ∈ₘ a := Classical.byContradiction fun n =>
        ex ⟨a,ha,(fun _ _ => Iff.rfl),n⟩
      refine ⟨a,ha,?_⟩
      intro c hc
      rcases m c hc with ac|ac
      · have kc : k ∈ₘ c := Classical.byContradiction fun n => ex ⟨c,hc,ac,n⟩
        refine .inl ?_
        intro j jl
        rcases (h j).mp jl with jk|rfl
        · exact ac j jk
        · exact iff_of_true ka kc
      · exact .inr (up a c (fun _ _ => Iff.rfl) ac)

def Basic (w C T : M) := ∃ k a, k ∈ₘ w ∧ a ∈ₘ C ∧ Cylinder C k a T
def Basics (w C X : M) := ∀ T, T ∈ₘ X ↔ Basic w C T

theorem ZF.cylinder (Z : ZF M) (C k a : M) : ∃ T, Cylinder C k a T := by
  apply Z.sep C (MatchBits k a)
  change D (fun v : Fin 1 → M => MatchBits k a (v 0))
  unfold MatchBits
  by_formula

theorem ZF.basicSpace (Z : ZF M) (w C : M) : ∃ X, Basics w C X := by
  obtain ⟨p,hp⟩ := Z.power C
  have d : D (fun v : Fin 1 → M => Basic w C (v 0)) := by
    unfold Basic Cylinder MatchBits
    by_formula
  obtain ⟨X,hX⟩ := Z.sep p (Basic w C) d
  refine ⟨X,fun T => (hX T).trans ⟨And.right,?_⟩⟩
  intro h
  refine ⟨(hp T).mpr ?_,h⟩
  obtain ⟨_,_,_,_,e⟩ := h
  exact fun x hx => ((e x).mp hx).1

def Avoid (C A S k a : M) := a ∈ₘ C ∧
  ∀ x, x ∈ₘ C → MatchBits k a x → x ∈ₘ A ∧ ¬ x ∈ₘ S

def FirstCylinder (w C A S T : M) :=
  ∃ k a, k ∈ₘ w ∧ Avoid C A S k a ∧ Cylinder C k a T ∧
    (∀ i, i ∈ₘ k → ¬ ∃ b, Avoid C A S i b) ∧
    (∀ b, Avoid C A S k b → Fav k a b)

theorem FirstCylinder.properties (h : FirstCylinder w C A S T) :
    Basic w C T ∧ Sub T A ∧ Disjoint T S := by
  obtain ⟨k,a,kw,⟨ac,e⟩,t,_⟩ := h
  have p (x : M) (hx : x ∈ₘ T) := ((t x).mp hx).elim (e x)
  exact ⟨⟨k,a,kw,ac,t⟩,fun x hx => (p x hx).1,fun x hx => (p x hx).2⟩

theorem FirstCylinder.unique {B : M} (h : FirstCylinder w C A S T)
    (g : FirstCylinder w C A S B) (Z : ZF M) (hw : Omega w) : T = B := by
  obtain ⟨k,a,kw,ha,ht,mk,ma⟩ := h
  obtain ⟨l,b,lw,hb,hu,ml,mb⟩ := g
  have e := (Z.compareNat hw k kw l lw).resolve_right fun dis =>
    dis.elim (fun kl => ml k kl ⟨a,ha⟩) (fun lk => mk l lk ⟨b,hb⟩)
  subst l
  have ab := (ma b hb).anti (mb a ha) Z hw kw
  apply Z.ext
  intro x
  rw [ht x,hu x]
  exact and_congr_right fun _ => ⟨fun ax j hj => (ab j hj).symm.trans (ax j hj),
    fun bx j hj => (ab j hj).trans (bx j hj)⟩

theorem Thin.first (h : Thin w C S) (Z : ZF M) (hw : Omega w)
    (ha : Basic w C A) : ∃ T, FirstCylinder w C A S T := by
  obtain ⟨k,a,kw,ac,ca⟩ := ha
  obtain ⟨l,b,lw,bc,kl,ab,out⟩ := h.2 k a kw ac
  have av : Avoid C A S l b := by
    refine ⟨bc,?_⟩
    intro x xc bx
    exact ⟨(ca x).mpr ⟨xc,fun j jk => (ab j jk).trans (bx j (kl j jk))⟩,out x xc bx⟩
  have d : D (fun v : Fin 1 → M => ∃ b, Avoid C A S (v 0) b) := by
    unfold Avoid MatchBits
    by_formula
  obtain ⟨L,hL⟩ := Z.sep w (fun i => ∃ b, Avoid C A S i b) d
  obtain ⟨i,il,mi⟩ := Z.regular L ⟨l,(hL l).mpr ⟨lw,b,av⟩⟩
  obtain ⟨iw,c,ci⟩ := (hL i).mp il
  have d' : D (fun v : Fin 1 → M => Avoid C A S i (v 0)) := by
    unfold Avoid MatchBits
    by_formula
  obtain ⟨B,hB⟩ := Z.sep C (Avoid C A S i) d'
  obtain ⟨e,eb,me⟩ := Z.firstBits hw ⟨c,(hB c).mpr ⟨ci.1,ci⟩⟩ i iw
  obtain ⟨T,ht⟩ := Z.cylinder C i e
  exact ⟨T,i,e,iw,((hB e).mp eb).2,ht,
    fun j ji ex => mi j ji ((hL j).mpr ⟨Z.transOmega hw i iw j ji,ex⟩),
    fun f hf => me f ((hB f).mpr ⟨hf.1,hf⟩)⟩
end IU845
