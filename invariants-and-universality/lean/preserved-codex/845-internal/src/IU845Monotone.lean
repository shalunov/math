import IU845Strips
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C z o Y q μ ρ p K T t g : M}

def Window (w C z μ ρ g T : M) :=
  Graph g (fun i => i ∈ₘ w) (fun H => Strips w C z μ ρ H T) ∧
  ∀ i j H L, i ∈ₘ j → At g i H → At g j L → ∀ r t, At H r t → At L r t
def Appears (g r t : M) := ∃ i H, At g i H ∧ At H r t
def Found (C μ g p t : M) := ∃ i H, At g i H ∧ High C μ H p t

theorem Window.vertical (h : Window w C z μ ρ g T) (Z : ZF M)
    (s : Scope w C μ z o Y q) (tc : t ∈ₘ C) :
    ∃ B v, At μ B v ∧ (∀ r, r ∈ₘ B ↔ r ∈ₘ C ∧ Appears g r t) ∧
      ∀ p, p ∈ₘ v ↔ Found C μ g p t := by
  have coin := s.2.2.2.2.2.1.1.1
  let P (i r : M) := r ∈ₘ C ∧ ∃ H, At g i H ∧ At H r t
  have d : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by
    unfold P
    by_formula
  have ex : ∀ i, i ∈ₘ w → ∃ A, Borel w C A ∧ ∀ r, r ∈ₘ A ↔ P i r := by
    intro i iw
    obtain ⟨H,ih⟩ := h.1.get iw
    obtain ⟨A,a,e⟩ := (h.1.pair ih).2.sectionSet tc
    refine ⟨A,a,fun r => (e r).trans (and_congr_right fun _ => ?_)⟩
    exact ⟨fun r' => ⟨H,ih,r'⟩,fun ⟨_,il,l⟩ => h.1.uniq il ih ▸ l⟩
  obtain ⟨f,gf,e⟩ := Z.setSequence w P (Borel w C) d ex
  obtain ⟨B,b,un⟩ := BorelSequence.union gf Z
  obtain ⟨v,bv⟩ := coin.1.get b
  have inc : ∀ i j A D, i ∈ₘ j → At f i A → At f j D → Sub A D := by
    intro i j A D ij ia jd r ra
    obtain ⟨rc,H,ih,rh⟩ := (e i A ia r).mp ra
    obtain ⟨L,jl⟩ := h.1.get (gf.pair jd).1
    exact (e j D jd r).mpr ⟨rc,L,jl,h.2 i j H L ij ih jl r t rh⟩
  refine ⟨B,v,bv,?_,?_⟩
  · intro r
    rw [un r]
    constructor
    · rintro ⟨i,A,ia,ra⟩
      obtain ⟨rc,H,ih,rh⟩ := (e _ _ ia r).mp ra
      exact ⟨rc,i,H,ih,rh⟩
    · rintro ⟨rc,i,H,ih,rh⟩
      obtain ⟨A,ia⟩ := gf.get (h.1.pair ih).1
      exact ⟨i,A,ia,(e _ _ ia r).mpr ⟨rc,H,ih,rh⟩⟩
  · intro p
    constructor
    · intro pv
      obtain ⟨i,A,u,ia,au,pu⟩ := increasing_test Z s coin gf inc un bv pv
      obtain ⟨H,ih⟩ := h.1.get (gf.pair ia).1
      refine ⟨i,H,ih,A,u,?_,au,pu⟩
      exact fun r => (e _ _ ia r).trans (and_congr_right fun _ =>
        ⟨fun ⟨_,il,l⟩ => h.1.uniq il ih ▸ l,fun t' => ⟨H,ih,t'⟩⟩)
    · rintro ⟨i,H,ih,A,u,eq,au,pu⟩
      obtain ⟨S,is'⟩ := gf.get (h.1.pair ih).1
      apply coin.mono Z s.1 au bv _ p pu
      intro r ra
      obtain ⟨rc,rh⟩ := (eq r).mp ra
      exact (un r).mpr ⟨i,S,is',(e i S is' r).mpr ⟨rc,H,ih,rh⟩⟩

theorem Window.bound (h : Window w C z μ ρ g T) (Z : ZF M)
    (s : Scope w C μ z o Y q) (law : FiniteLaw w ρ (Borel w C)) (fp : Frac w p) :
    ∃ A u, At ρ A u ∧ Priced w p u T ∧ ∀ t, t ∈ₘ A ↔ t ∈ₘ C ∧ Found C μ g p t := by
  have coin := s.2.2.2.2.2.1.1.1
  let P (i t : M) := t ∈ₘ C ∧ ∃ H, At g i H ∧ High C μ H p t
  have d : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by
    unfold P High
    by_formula
  have ex (i : M) (iw : i ∈ₘ w) : ∃ A u, At ρ A u ∧ Priced w p u T ∧
      ∀ t, t ∈ₘ A ↔ P i t := by
    obtain ⟨H,ih⟩ := h.1.get iw
    obtain ⟨A,u,au,c,e⟩ := (h.1.pair ih).2.bound Z s law fp
    exact ⟨A,u,au,c,fun t => (e t).trans (and_congr_right fun _ =>
      ⟨fun f => ⟨H,ih,f⟩,fun ⟨_,il,l⟩ => h.1.uniq il ih ▸ l⟩)⟩
  obtain ⟨f,gf,e⟩ := Z.setSequence w P (Borel w C) d (by
    intro i iw
    obtain ⟨A,_,a,_,r⟩ := ex i iw
    exact ⟨A,(law.1.pair a).1,r⟩)
  obtain ⟨A,ba,un⟩ := BorelSequence.union gf Z
  obtain ⟨u,au⟩ := law.1.get ba
  have inc : ∀ i j B D, i ∈ₘ j → At f i B → At f j D → Sub B D := by
    intro i j B D ij ib jd t tb
    obtain ⟨tc,H,ih,S,x,sec,sx,px⟩ := (e i B ib t).mp tb
    obtain ⟨L,jl⟩ := h.1.get (gf.pair jd).1
    obtain ⟨V,vb,v⟩ := (h.1.pair jl).2.sectionSet tc
    obtain ⟨y,vy⟩ := coin.1.get vb
    refine (e _ _ jd t).mpr ⟨tc,L,jl,V,y,v,vy,coin.mono Z s.1 sx vy ?_ p px⟩
    intro r rs
    obtain ⟨rc,rh⟩ := (sec r).mp rs
    exact (v r).mpr ⟨rc,h.2 i j H L ij ih jl r t rh⟩
  refine ⟨A,u,au,?_,?_⟩
  · intro r ru
    obtain ⟨i,B,x,ib,bx,rx⟩ := increasing_test Z s law gf inc un au ru
    obtain ⟨D,y,dy,pr,t⟩ := ex i (gf.pair ib).1
    rw [Z.ext D B (fun l => (t l).trans (e _ _ ib l).symm)] at dy
    exact pr r (law.1.uniq bx dy ▸ rx)
  · intro t
    rw [un t]
    constructor
    · rintro ⟨i,B,ib,tb⟩
      obtain ⟨tc,H,ih,h'⟩ := (e _ _ ib t).mp tb
      exact ⟨tc,i,H,ih,h'⟩
    · rintro ⟨tc,i,H,ih,h'⟩
      obtain ⟨B,ib⟩ := gf.get (h.1.pair ih).1
      exact ⟨i,B,ib,(e _ _ ib t).mpr ⟨tc,H,ih,h'⟩⟩
end IU845
