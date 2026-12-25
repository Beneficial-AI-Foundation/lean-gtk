# Reads and works Counter through UI Automation, as a screen reader does (docs/windows.md, 22.12b). Run by
# scripts/win-smoke.py with the number of the process. Prints `ok`, or what was wrong. ASCII only:
# Windows PowerShell reads a file without a mark in the code page of the system.
param([int]$Id)
$ErrorActionPreference = 'Stop'
Add-Type -AssemblyName UIAutomationClient, UIAutomationTypes
$element = [System.Windows.Automation.AutomationElement]
$type = [System.Windows.Automation.ControlType]

function Find-View($kind, $name) {
    $window.FindFirst('Descendants', (New-Object System.Windows.Automation.AndCondition(
        (New-Object System.Windows.Automation.PropertyCondition($element::ControlTypeProperty, $kind)),
        (New-Object System.Windows.Automation.PropertyCondition($element::NameProperty, $name)))))
}
function Wait-For($what, $test) {
    $end = (Get-Date).AddSeconds(10)
    do {
        $found = & $test
        if ($found) { return $found }
        Start-Sleep -Milliseconds 20
    } while ((Get-Date) -lt $end)
    Write-Output "no $what"
    exit 1
}

$mine = New-Object System.Windows.Automation.PropertyCondition($element::ProcessIdProperty, $Id)
$window = $element::RootElement.FindFirst('Children', $mine)
$plus = Wait-For 'button +' { Find-View $type::Button '+' }
$null = Wait-For 'text 0' { Find-View $type::Text '0' }
$reset = Wait-For 'button Reset' { Find-View $type::Button 'Reset' }
if ($reset.Current.IsEnabled) { 'Reset is enabled at the start'; exit 1 }
$press = $plus.GetCurrentPattern([System.Windows.Automation.InvokePattern]::Pattern)
$press.Invoke()
$press.Invoke()
$null = Wait-For 'text 2' { Find-View $type::Text '2' }
$null = Wait-For 'enabled Reset' { $reset.Current.IsEnabled }
$field = Wait-For 'field' { Find-View $type::Edit 'Your name' }
$value = $field.GetCurrentPattern([System.Windows.Automation.ValuePattern]::Pattern)
$name = 'J' + [char]0xFC + 'rgen'
$value.SetValue($name)
$null = Wait-For 'greeting' { Find-View $type::Text "Hello, $name" }
$null = Wait-For 'value' { $value.Current.Value -eq $name }
$reset.GetCurrentPattern([System.Windows.Automation.InvokePattern]::Pattern).Invoke()
$null = Wait-For 'text 0 after Reset' { Find-View $type::Text '0' }
'ok'
