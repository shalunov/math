import PermJoinIndependent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

open IU823FO
variable {T D₀ N Z₀ A : M.obj}

/-- The partition is independent of the alphabet. At cut n take C to be all
n-bit words. On full streams take C to be the original Cantor carrier. -/
def Splits (M : Sets.{u}) (U K L δ S X t y : M.obj) :=
  ∃ v w, M.mem v S ∧ M.mem w X ∧ t = M.ordered v w ∧
    ∃ u, Copies M U y u ∧ Pack M K δ u v ∧ Copies M L y w

include z
theorem product_chart (hu : M.sub U I)
    (hl : ∀ i, M.mem i L ↔ M.mem i I ∧ ¬ M.mem i U)
    (hd : M.Map δ U K) (ht : product M U C T)
    (hs : ∀ y, M.mem y S ↔ Independent M U K δ C T y)
    (hz : maps M I C Z) (hz' : maps M U C Z₀) (hx : maps M L C X)
    (hp : product M S X P) :
    ∃ f, M.Map f Z P ∧ M.InjOn f Z ∧ M.Onto f Z P ∧
      ∀ y, M.mem y Z → Splits M U K L δ S X (M.app f y) y := by
  let B := Link.carrier z
  have li : M.sub L I := fun _ m => ((hl _).mp m).1
  obtain ⟨S',k,spec,km,ki,ko,pack⟩ := block_bijection z hd ht hz'
  have e' : S' = S := z.ext _ _ fun v => (spec v).trans (hs v).symm
  subst S'
  let r (y t) := ∃ u w, M.mem u Z₀ ∧ M.mem w X ∧ Copies M U y u ∧
    Copies M L y w ∧ ∃ v, M.atPair k u v ∧ t = M.ordered v w
  have dr : D (base B).up (fun a => r a.1 a.2) := by
    unfold r
    apply D.ex
    apply D.ex
    refine ((V.last _).up.mem (V.const Z₀)).and (((V.last _).mem (V.const X)).and
      ((dCopies U (V.root B).up.up.up (V.last _).up).and
        ((dCopies L (V.root B).up.up.up (V.last _)).and ?_)))
    unfold IU16410.Sets.atPair
    fo
  have eq (y) (m : M.mem y Z) (t v) (a' : r y t) (b' : r y v) : v = t := by
    obtain ⟨u,w,n,l,a,c,j,p,rfl⟩ := a'
    obtain ⟨u',w',n',l',a₁,c₁,j',p₁,rfl⟩ := b'
    have ym := (hz _).mp m
    have ueq := z.mapext ((hz' _).mp n) ((hz' _).mp n') (fun i d =>
      ((copies_iff z hu ym ((hz' _).mp n)).mp a _ d).symm.trans
        ((copies_iff z hu ym ((hz' _).mp n')).mp a₁ _ d))
    have weq := z.mapext ((hx _).mp l) ((hx _).mp l') (fun i d =>
      ((copies_iff z li ym ((hx _).mp l)).mp c _ d).symm.trans
        ((copies_iff z li ym ((hx _).mp l')).mp c₁ _ d))
    rw [← z.app_eq km p₁,← z.app_eq km p,ueq,weq]
  obtain ⟨f,fm,rows⟩ := unique_graph z (X:=Z) (Y:=P) dr (by
    intro y m
    have ym := (hz _).mp m
    obtain ⟨u,um,e⟩ := z.restrict ym hu (fun i h => (ym.2 _ (hu _ h)).1)
    obtain ⟨w,wm,e'⟩ := z.restrict ym li (fun i h => (ym.2 _ (li _ h)).1)
    have n := (hz' _).mpr um
    have l := (hx _).mpr wm
    exact ⟨_,(hp _).mpr ⟨_,_,(km.2 _ n).1,l,rfl⟩,u,w,n,l,
      (copies_iff z hu ym um).mpr (fun _ a' => (e _ a').symm),
      (copies_iff z li ym wm).mpr (fun _ a' => (e' _ a').symm),_,(km.2 _ n).2,rfl⟩)
    (fun y m t _ a' v _ b' => eq y m t v a' b')
  refine ⟨f,fm,?_,?_,?_⟩
  · intro y y' m m' e
    obtain ⟨u,w,n,l,a,c,j,p,t⟩ := rows y m
    obtain ⟨u',w',n',l',a₁,c₁,j',p₁,t'⟩ := rows y' m'
    rw [t,t',← z.app_eq km p,← z.app_eq km p₁] at e
    obtain ⟨q,rfl⟩ := z.orderedEq e
    obtain rfl := ki _ _ n n' q
    exact glue_unique z hu hl ((hz' _).mp n) ((hx _).mp l) ((hz _).mp m) ((hz _).mp m') a c a₁ c₁
  · intro t m
    obtain ⟨v,w,n,l,rfl⟩ := (hp _).mp m
    obtain ⟨u,i,rfl⟩ := ko v n
    obtain ⟨y,ym,a,c⟩ := glue z hu hl ((hz' _).mp i) ((hx _).mp l)
    have p := (hz _).mpr ym
    exact ⟨y,p,eq y p _ _ ⟨u,w,i,l,a,c,_,(km.2 _ i).2,rfl⟩ (rows _ p)⟩
  · intro y m
    obtain ⟨u,w,n,l,a,c,j,p,t⟩ := rows y m
    rw [← z.app_eq km p] at t
    exact ⟨_,w,(km.2 _ n).1,l,t,u,a,pack _ n,c⟩

theorem product_counts (hu : M.sub U I) (hd : M.Map δ U K)
    (hz : maps M I C Z) :
    ∃ L T S X P f, (∀ i, M.mem i L ↔ M.mem i I ∧ ¬ M.mem i U) ∧
      product M U C T ∧ (∀ y, M.mem y S ↔ Independent M U K δ C T y) ∧
      maps M L C X ∧ product M S X P ∧
      M.Map f Z P ∧ M.InjOn f Z ∧ M.Onto f Z P ∧
      (∀ y, M.mem y Z → Splits M U K L δ S X (M.app f y) y) ∧
      ∀ A, M.sub A P → ∃ E, (∀ y, M.mem y E ↔ M.mem y Z ∧ M.mem (M.app f y) A) ∧
        M.Equinum E A := by
  obtain ⟨L,hl⟩ := z.complement I U
  obtain ⟨T,ht⟩ := z.prod_exists U C
  obtain ⟨X,hx⟩ := z.maps_exists L C
  obtain ⟨Z₀,hz'⟩ := z.maps_exists U C
  obtain ⟨S,_,hs,_⟩ := block_bijection z hd ht hz'
  obtain ⟨P,hp⟩ := z.prod_exists S X
  obtain ⟨f,hf,i,o',r⟩ := product_chart z hu hl hd ht hs hz hz' hx hp
  exact ⟨L,T,S,X,P,f,hl,ht,hs,hx,hp,hf,i,o',r,fun _ a' => event_size z hf i o' a'⟩
end IU874.PermJoin
