import IU4102BottomLayout
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}

def BottomLine (z₀ f X B : V) : Prop :=
  ∀ m l x, val f m l → (val B l x ↔ rel X z₀ m x)

def BoardLabel (z₀ f g X Y l x : V) : Prop :=
  (∃ m, val f m l ∧ rel X z₀ m x) ∨ ∃ m, val g m l ∧ rel Y z₀ m x

def boardLabelF (z₀ f g X Y l x : Nat) : F :=
  alt (ex (both (valF (f+1) 0 (l+1)) (relF (X+1) (z₀+1) 0 (x+1))))
    (ex (both (valF (g+1) 0 (l+1)) (relF (Y+1) (z₀+1) 0 (x+1))))

theorem boardLabelS (ρ : Nat → V) (z₀ f g X Y l x : Nat) :
    sat (boardLabelF z₀ f g X Y l x) ρ ↔
      BoardLabel (ρ z₀) (ρ f) (ρ g) (ρ X) (ρ Y) (ρ l) (ρ x) := by
  simp only [BoardLabel,boardLabelF,orS,exS,andS,valS,relS,push]

def GluedBottom (w z₀ f g X Y B : V) : Prop :=
  fam B (el w) ∧ ∀ l x, val B l x ↔ l ∈ w ∧ BoardLabel z₀ f g X Y l x

def gluedBottomF (w z₀ f g X Y B : Nat) : F :=
  both (rankFamF w B) (.all (.all (iffF (valF (B+2) 1 0)
    (both (.mem 1 (w+2)) (boardLabelF (z₀+2) (f+2) (g+2) (X+2) (Y+2) 1 0)))))

theorem gluedBottomS (ρ : Nat → V) (w z₀ f g X Y B : Nat) :
    sat (gluedBottomF w z₀ f g X Y B) ρ ↔
      GluedBottom (ρ w) (ρ z₀) (ρ f) (ρ g) (ρ X) (ρ Y) (ρ B) := by
  simp only [GluedBottom,gluedBottomF,andS,rankFamS,sat,iffS,valS,boardLabelS,push]

theorem BottomLayout.agrees (H : ZF V) (za : z₀ ∈ a) (ha : ord a) (ka : k ∈ a) (zz : void z₀)
    (lay : BottomLayout w k c₀ c₁ f g) (pair' : TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ X Y)
    (ml : val f m l) (nl : val g n l) :
    ∀ x, rel X z₀ m x ↔ rel Y z₀ n x := by
  by_cases zk : void k
  · cases emptyEq H zz zk
    exact pair'.2.1 _ _ ((lay.same _ _ _ ml nl).1 zk)
  cases (lay.same _ _ _ ml nl).2 zk
  rcases comparable H ha za ka with (zk'|rfl)|kz
  · exact relReplace (pair'.1 z₀ zk') _
  · exact (zk zz).elim
  exact (zz _ kz).elim

theorem BottomLayout.glue (H : ZF V) (ha : ord a) (ka : k ∈ a) (zz : void z₀) (za : z₀ ∈ a)
    (lay : BottomLayout w k c₀ c₁ f g) (rx : RawAddressData w a X) (ry : RawAddressData w a Y)
    (pair' : TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ X Y) :
    ∃ B, graph B (el w) (fun v => graph v (el w) Bits) ∧
      ∀ T, GluedBottom w z₀ f g X Y T ↔ T = B := by
  have same {l x y} (lx : BoardLabel z₀ f g X Y l x) (ly : BoardLabel z₀ f g X Y l y) : x = y := by
    rcases lx with ⟨m,ml,mx⟩|⟨m,ml,mx⟩ <;> rcases ly with ⟨n,nl,ny⟩|⟨n,nl,ny⟩
    · cases lay.inj₀ _ _ _ ml nl
      exact rx.cellUnique mx ny
    · exact ry.cellUnique ((lay.agrees H za ha ka zz pair' ml nl x).mp mx) ny
    · exact rx.cellUnique ((lay.agrees H za ha ka zz pair' nl ml x).mpr mx) ny
    cases lay.inj₁ _ _ _ ml nl
    exact ry.cellUnique mx ny
  obtain ⟨B,gb,read⟩ := codedGraph H (A := el w) (T := fun v => graph v (el w) Bits)
    ⟨w,fun _ => Iff.rfl⟩ (BoardLabel z₀ f g X Y)
    (boardLabelF 2 3 4 5 6 1 0) (push z₀ (push f (push g (push X fun _ => Y))))
    (by intros; simp only [boardLabelS,push]) (by
      intro l lw
      have ex' : ∃ x, BoardLabel z₀ f g X Y l x ∧ graph x (el w) Bits := by
        rcases lay.covers l lw with ⟨m,ml⟩|⟨m,ml⟩
        · obtain ⟨x,h,xh,mx⟩ := rx.cellAt za (typed lay.left ml).1
          exact ⟨x,.inl ⟨m,ml,h,xh,mx⟩,(typed (rx.roster xh) mx).2.1 zz⟩
        obtain ⟨x,h,xh,mx⟩ := ry.cellAt za (typed lay.right ml).1
        exact ⟨x,.inr ⟨m,ml,h,xh,mx⟩,(typed (ry.roster xh) mx).2.1 zz⟩
      obtain ⟨x,lx,gx⟩ := ex'
      exact ⟨x,gx,fun y => ⟨fun h => same h lx,fun e => e.symm ▸ lx⟩⟩)
  have st : GluedBottom w z₀ f g X Y B := ⟨retype gb (fun _ _ _ => trivial),read⟩
  exact ⟨B,gb,fun T => ⟨fun h => graphValUnique H h.1 st.1 fun l x =>
    (h.2 l x).trans (st.2 l x).symm,fun e => e.symm ▸ st⟩⟩

structure GluedChart (w z₀ f g V₀ V₁ p : V) : Prop where
  fn : graph p (RealStream w) (fun B => graph B (el w) (fun v => graph v (el w) Bits))
  lines : ∀ r X Y B, val V₀ r X → val V₁ r Y → val p r B →
    BottomLine z₀ f X B ∧ BottomLine z₀ g Y B

theorem OpenTypedChart.glued (H : ZF V) (ha : ord a) (ka : k ∈ a) (zz : void z₀) (za : z₀ ∈ a)
    (lay : BottomLayout w k c₀ c₁ f g)
    (chart : PhysicalChart w a I z o N X h)
    (full : OpenTypedChart w a I z o N X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁) :
    ∃ p, GluedChart w z₀ f g V₀ V₁ p := by
  obtain ⟨p,gp,read⟩ := codedGraph H (A := RealStream w)
    (T := fun B => graph B (el w) (fun v => graph v (el w) Bits)) (graphSpace H w w)
    (fun r B => ∃ Y Z, val V₀ r Y ∧ val V₁ r Z ∧ GluedBottom w z₀ f g Y Z B)
    (ex (ex (both (valF 4 3 1) (both (valF 5 3 0) (gluedBottomF 6 7 8 9 1 0 2)))))
    (push V₀ (push V₁ (push w (push z₀ (push f fun _ => g)))))
    (by intros; simp only [exS,andS,valS,gluedBottomS,push]) (by
      intro r gr
      obtain ⟨Y,ry⟩ := total full.graphs.1 gr
      obtain ⟨Z,rz⟩ := total full.graphs.2 gr
      obtain ⟨yx,zx,tp⟩ := (full.exactRange _ _).mp ⟨r,ry,rz⟩
      obtain ⟨B,gb,eb⟩ := lay.glue H ha ka zz za ((chart.space _).mp yx) ((chart.space _).mp zx) tp
      refine ⟨B,gb,fun T => ⟨?_,fun eq => ⟨Y,Z,ry,rz,(eb _).mpr eq⟩⟩⟩
      rintro ⟨_,_,ry',rz',tp'⟩
      cases unique full.graphs.1 ry ry'
      cases unique full.graphs.2 rz rz'
      exact (eb _).mp tp')
  refine ⟨p,gp,?_⟩
  intro r Y Z B ry rz rb
  obtain ⟨_,_,_,ry',rz',b⟩ := (read _ _).mp rb
  cases unique full.graphs.1 ry ry'
  cases unique full.graphs.2 rz rz'
  constructor
  · intro m l x ml
    have h₀ (v) (mv : rel Y z₀ m v) := (b.2 l v).mpr ⟨(typed lay.left ml).2,.inl ⟨m,ml,mv⟩⟩
    obtain ⟨v,mv⟩ := ((chart.space _).mp (typed full.graphs.1 ry).2).cellAt za (typed lay.left ml).1
    exact ⟨fun lx => unique b.1 (h₀ _ mv) lx ▸ mv,h₀ _⟩
  intro n l x nl
  have h₁ (v) (nv : rel Z z₀ n v) := (b.2 l v).mpr ⟨(typed lay.right nl).2,.inr ⟨n,nl,nv⟩⟩
  obtain ⟨v,nv⟩ := ((chart.space _).mp (typed full.graphs.2 rz).2).cellAt za (typed lay.right nl).1
  exact ⟨fun lx => unique b.1 (h₁ _ nv) lx ▸ nv,h₁ _⟩

#print axioms BottomLayout.agrees
#print axioms BottomLayout.glue
#print axioms OpenTypedChart.glued
end IU4102.Native
