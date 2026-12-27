import IU846Neighborhood

/-! Finitary control of each search and primitive-recursion run. The
compared computation may be undefined. Whenever it is defined, the finite
support guarantees agreement even if the second run uses different graphs. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal IU822Internal.Oracle
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {i j t f g x y : M} {z : d.ZF}

def stepOk (z : d.ZF) (j a R m u : M) :=
  ∃ l v w p q, succ m l ∧ app R m v ∧ app R l w ∧
    pairCode m v p ∧ pairCode a p q ∧ safe z j q w u

theorem stepForm (z : d.ZF) (j a R : M) : internal₂ (stepOk z j a R) := by
  have : Nonempty M := ⟨d.z⟩
  intro α m u cm cu
  tfm <;> first | (cases cm <;> solveCoords) | (cases cu <;> solveCoords)

theorem nearRec (sf : stable z t i f) (sg : stable z t j g) (run : precRun f g x y) :
    near d t (fun u => ∀ F G, traced z u i F → traced z u j G →
      ∀ Y, precRun F G x Y → y = Y) := by
  have : Nonempty M := ⟨d.z⟩
  have h := zf822 z
  obtain ⟨a,n,e,w,len,R,b,ax,ez,ow,lenN,gr,ab,rb,ry,steps⟩ := run
  have nn := (nat822 z n).mp ax.2.1
  have good : near d t (fun u => ∀ m, E m n → stepOk z j a R m u) := by
    apply near.all z nn _ (stepForm z _ _ _)
    intro m mn
    obtain ⟨l,v,r,p,q,ml,mv,lr,mp,aq,qr⟩ := steps m ((memDef _ _).mpr mn)
    exact (sg.2 q r qr).mono fun _ _ safeQ => ⟨l,v,r,p,q,ml,mv,lr,mp,aq,safeQ⟩
  apply (near.both z (sf.2 _ _ ab) good).mono
  rintro u _ ⟨safeA,safeG⟩ F G tf tg Y
    ⟨a',n',e',w',len',S,b',ax',ez',ow',lenN',gs,ab',sb,sy,steps'⟩
  obtain ⟨rfl,rfl⟩ := ax.inj h ax'
  obtain rfl := zf_zero_unique h ez ez'
  obtain rfl := safeA F tf _ ab'
  have eq : ∀ m, d.N m → traceEqual R S n m := by
    refine (zf842 z).induct _ (by tfm) ?_ ?_
    · have eq := zf_zero_unique h (zero822 z) ez
      intro _ v v' rv sv
      rw [eq] at rv sv
      exact (app_unique gr rv rb).trans (app_unique gs sb sv)
    intro m l _ ml ih le v v' rv sv
    have sl := (succ822 m l).mpr ml
    have mn : mem m n := le.elim (fun a => ax.2.1.transitive h _ _ a sl.self)
      (fun e => e ▸ sl.self)
    obtain ⟨l₁,r,s,p,q,ml₁,mr,ls,mp,aq,sq⟩ := safeG m ((memDef _ _).mp mn)
    obtain ⟨l₂,r',s',p',q',ml₂,mr',ls',mp',aq',qs'⟩ := steps' m mn
    have eq₁ := zf_succ_unique h sl ml₁
    have eq₂ := zf_succ_unique h sl ml₂
    subst l₁ l₂
    obtain rfl := ih (.inl mn) _ _ mr mr'
    obtain rfl := mp.unique h mp'
    obtain rfl := aq.unique h aq'
    exact (app_unique gr rv ls).trans ((sq G tg s' qs').trans (app_unique gs ls' sv))
  exact eq n nn (.inr rfl) _ _ ry sy

def checkOk (z : d.ZF) (i x R m u : M) :=
  ∃ p v, pairCode x m p ∧ app R m v ∧ safe z i p v u

theorem checkForm (z : d.ZF) (i x R : M) : internal₂ (checkOk z i x R) := by
  have : Nonempty M := ⟨d.z⟩
  intro α m u cm cu
  tfm <;> first | (cases cm <;> solveCoords) | (cases cu <;> solveCoords)

theorem nearSearch (sf : stable z t i f) (ny : nat y) (run : searchRun f x y) :
    near d t (fun u => ∀ F, traced z u i F → ∀ Y, nat Y → searchRun F x Y → y = Y) := by
  have h := zf822 z
  obtain ⟨len,w,R,e,lenN,ow,gr,ez,ry,steps,first⟩ := run
  have nn := (nat822 z _).mp (ny.succ h lenN)
  have good : near d t (fun u => ∀ m, E m len → checkOk z i x R m u) := by
    apply near.all z nn _ (checkForm z _ _ _)
    intro m ml
    obtain ⟨p,v,mp,pv,mv⟩ := steps m ((memDef _ _).mpr ml)
    exact (sf.2 p v pv).mono fun _ _ a => ⟨p,v,mp,mv,a⟩
  apply good.mono
  rintro u _ safeG F tf Y nY ⟨len',w',S,e',lenN',ow',gs,ez',sy,steps',first'⟩
  obtain rfl := zf_zero_unique h ez ez'
  have eq (m : M) (ml : mem m len) (ml' : mem m len') : ∀ v, app R m v ↔ app S m v := by
    obtain ⟨p,v,mp,mv,pv⟩ := safeG m ((memDef _ _).mp ml)
    obtain ⟨q,v',mq,qv,mv'⟩ := steps' m ml'
    obtain rfl := mp.unique h mq
    obtain rfl := pv F tf _ qv
    exact fun _ => ⟨fun a => app_unique gr mv a ▸ mv',fun a => app_unique gs mv' a ▸ mv⟩
  rcases (zf842 z).tri ((nat822 z _).mp ny) ((nat822 z _).mp nY) with a|a|a
  · have m := (memDef _ _).mpr a
    exact (first' y m ((eq _ lenN.self ((lenN' y).mpr (.inl m)) e).mp ry)).elim
  · exact a
  · have m := (memDef _ _).mpr a
    exact (first Y m ((eq _ ((lenN Y).mpr (.inl m)) lenN'.self e).mpr sy)).elim

end IU846.Machine
