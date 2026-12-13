module

public import C9a.Defs
public import C9a.PowerBound

@[expose] public section


theorem solution : ShannonC7C9aLB.TargetStatement := by
  have h := ShannonC7C9aLB.finalSet_indep_and_card
  rcases ShannonC7C9aLB.exists_indep700_of_indep5 ShannonC7C9aLB.finalSet h.1 with ⟨S, hInd, hCard⟩
  refine ⟨S, hInd, ?_⟩
  rw [hCard, h.2]
  exact ShannonC7C9aLB.power_bound_700_any _ (fun _ _ => rfl)
